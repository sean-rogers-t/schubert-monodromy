module

public import ThreeGlobal.ExchangeOrbitChart

/-!
# Balanced subobjects of a diagonal block

A diagonal block has the same arrows as the ambient star, but arbitrary
vertex dimensions. On a constant chart for a subobject of the block,
the graph coordinates are algebraic over its arrow entries whenever
the relative Euler pairing vanishes.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

namespace Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {d : ArmVertex ι n → ℕ}

abbrev Family (d : ArmVertex ι n → ℕ) (L : Type) :=
  ∀ b : ArmArrow ι n, Matrix (Fin (d (armTarget b))) (Fin (d (armSource b))) L

abbrev Subspaces (d : ArmVertex ι n → ℕ) (L : Type) [Field L] :=
  ∀ v : ArmVertex ι n, Submodule L (Fin (d v) → L)

def ranks (T : Subspaces d L) : VectorZ ι n := fun v => finrank L (T v)

def keeps (M : Family d L) (T : Subspaces d L) : Prop :=
  ∀ b, Carries (M b) (T (armSource b)) (T (armTarget b))

abbrev Index (d : ArmVertex ι n → ℕ) :=
  Σ b : ArmArrow ι n, Fin (d (armTarget b)) × Fin (d (armSource b))

def values (M : Family d L) : Index d → L := fun t => M t.1 t.2.1 t.2.2

structure Chart (K : Type) [Field K] (d : ArmVertex ι n → ℕ) (r : VectorZ ι n) where
  gauge : ∀ v : ArmVertex ι n, Gauge K (d v) (r v).toNat

namespace Chart

variable {r : VectorZ ι n} (g : Chart K d r)

abbrev Dom (v : ArmVertex ι n) := (g.gauge v).vertex.Dom
abbrev Cod (v : ArmVertex ι n) := (g.gauge v).vertex.Cod
abbrev Graphs (L : Type) := ∀ v : ArmVertex ι n, Matrix (g.Cod v) (g.Dom v) L

private def spaces (X : g.Graphs L) : Subspaces d L := fun v => (g.gauge v).plane (X v)

private theorem good_of_rank {U : Submodule L (Fin n → L)} {k : ℕ} (h : finrank L U = k) :
    Good k U := by
  let e := (finBasisOfFinrankEq L U h).equivFun.symm
  let f := U.subtype.comp e.toLinearMap
  have hi : Function.Injective f := U.subtype_injective.comp e.injective
  obtain ⟨d, hd⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f.toMatrix', d.toMatrix', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hd, LinearMap.toMatrix'_id]
  rw [LinearMap.mulVecLin_toMatrix']
  exact (LinearMap.range_comp_of_range_eq_top U.subtype e.range).trans U.range_subtype

private theorem exists_chart (K : Type) [Field K] [Infinite K] [Algebra K L]
    (T : Subspaces d L) : ∃ (g : Chart K d (ranks T)) (X : g.Graphs L), g.spaces X = T := by
  have ht (v : ArmVertex ι n) : Good (ranks T v).toNat (T v) := by
    apply good_of_rank
    rw [ranks, Int.toNat_natCast]
  choose a ha using fun v => exists_gauge K (T v) (T v) (ht v) (ht v)
  let p := fun v => Classical.choice (ha v)
  exact ⟨⟨a⟩, fun v => (p v).patch.X, funext fun v => (p v).left⟩

abbrev Slot :=
  (Σ v : ArmVertex ι n, g.Cod v × g.Dom v) ⊕
  (Σ b : ArmArrow ι n, (g.Dom (armTarget b) × g.Dom (armSource b)) ⊕
    (g.Cod (armTarget b) × g.Cod (armSource b)) ⊕
    (g.Dom (armTarget b) × g.Cod (armSource b)))

private theorem card_vertex (v : ArmVertex ι n) :
    Fintype.card (g.Dom v) + Fintype.card (g.Cod v) = d v := by
  let a := g.gauge v
  have h := (Matrix.rank_mul_le_right a.front a.back).trans
    (Matrix.rank_le_card_height a.back)
  have k := (Matrix.rank_mul_le_right a.back a.front).trans
    (Matrix.rank_le_card_height a.front)
  rw [a.fb, Matrix.rank_one, Fintype.card_fin] at h
  rw [a.bf, Matrix.rank_one, Fintype.card_fin] at k
  have he := le_antisymm h k
  rw [Fintype.card_sum] at he
  exact he

private theorem card_slot [Fintype ι] (hr : 0 ≤ r) :
    (Nat.card g.Slot : ℤ) = Nat.card (Index d) + euler r (asInt d - r) := by
  classical
  have hd (v : ArmVertex ι n) : (Fintype.card (g.Dom v) : ℤ) = r v := by
    rw [show Fintype.card (g.Dom v) = (r v).toNat from (g.gauge v).size,
      Int.toNat_of_nonneg (hr v)]
  have hc (v : ArmVertex ι n) : (Fintype.card (g.Cod v) : ℤ) = (asInt d - r) v := by
    have h := g.card_vertex v
    have h' := hd v
    rw [Pi.sub_apply, asInt]
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Slot, Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, euler]
  simp only [Fintype.card_sum, Nat.cast_add] at hd hc
  simp only [hd, hc]
  have h (b : ArmArrow ι n) :
      r (armTarget b) * r (armSource b) +
      ((asInt d - r) (armTarget b) * (asInt d - r) (armSource b) +
        r (armTarget b) * (asInt d - r) (armSource b)) =
      (d (armTarget b) : ℤ) * d (armSource b) -
        r (armSource b) * (asInt d - r) (armTarget b) := by
    simp only [Pi.sub_apply, asInt]
    ring
  simp only [h, Finset.sum_sub_distrib, mul_comm ((asInt d - r) _) (r _)]
  abel

open PacketChart

private def blocks (X : g.Graphs L) (ar : Family d L) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex L :=
  split (X (armSource b)) (X (armTarget b))
    ((g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (ar b))

private def parameters (X : g.Graphs L) (ar : Family d L) : g.Slot → L
  | .inl ⟨v, i, j⟩ => X v i j
  | .inr ⟨b, .inl (i, j)⟩ => (g.blocks X ar b).U i j
  | .inr ⟨b, .inr (.inl (i, j))⟩ => (g.blocks X ar b).W i j
  | .inr ⟨b, .inr (.inr (i, j))⟩ => (g.blocks X ar b).B i j

private def graphs (x : g.Slot → L) : g.Graphs L :=
  fun v => Matrix.of fun i j => x (.inl ⟨v, i, j⟩)

private def freeBlocks (x : g.Slot → L) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex L where
  U := Matrix.of fun i j => x (.inr ⟨b, .inl (i, j)⟩)
  W := Matrix.of fun i j => x (.inr ⟨b, .inr (.inl (i, j))⟩)
  B := Matrix.of fun i j => x (.inr ⟨b, .inr (.inr (i, j))⟩)

private def recover (x : g.Slot → L) : Index d → L :=
  fun t => (g.gauge (armSource t.1)).unarrow (g.gauge (armTarget t.1))
    (glue (g.graphs x (armSource t.1)) (g.graphs x (armTarget t.1))
      (g.freeBlocks x t.1)) t.2.1 t.2.2

private theorem recover_map (x : g.Slot → L) (f : L →ₐ[K] E) :
    g.recover (f ∘ x) = f ∘ g.recover x := by
  funext t
  let b := t.1
  let M := glue (g.graphs x (armSource b)) (g.graphs x (armTarget b)) (g.freeBlocks x b)
  change _ = (((g.gauge (armSource b)).unarrow (g.gauge (armTarget b)) M).map f) t.2.1 t.2.2
  unfold M
  rw [← Gauge.unarrow_map, glue_map]
  rfl

private theorem recover_parameters {X : g.Graphs L} {ar : Family d L}
    (h : keeps ar (g.spaces X)) :
    g.recover (g.parameters X ar) = values ar := by
  funext t
  let b := t.1
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  have hc := (u.carries_iff v (ar b) (X (armSource b)) (X (armTarget b))).mp (h b)
  have he := glue_split _ _ _ hc
  change u.unarrow v (glue (X (armSource b)) (X (armTarget b))
    (split (X (armSource b)) (X (armTarget b)) (u.arrow v (ar b))))
      t.2.1 t.2.2 = _
  rw [he, Gauge.unarrow_arrow]
  rfl

private theorem generic_parameters [Fintype ι] {X : g.Graphs L} {ar : Family d L}
    (hi : AlgebraicIndependent K (values ar)) (hr : 0 ≤ r)
    (he : euler r (asInt d - r) = 0) (h : keeps ar (g.spaces X)) :
    AlgebraicIndependent K (g.parameters X ar) ∧
    ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range (values ar))) (g.parameters X ar i) := by
  apply square_parameters hi
  · have hc := g.card_slot hr
    rw [he, add_zero] at hc
    exact Int.ofNat_injective hc
  intro j
  let x := g.parameters X ar
  let F := IntermediateField.adjoin K (Set.range x)
  have eq : F.val ∘ g.recover (Cover.fieldEntries K x) = values ar := by
    rw [← g.recover_map]
    exact g.recover_parameters h
  rw [← eq]
  exact (g.recover (Cover.fieldEntries K x) j).property


end Chart

/-- Algebraic coordinates of a balanced subobject can only be moved by the
action on the relative algebraic closure of its own diagonal block. -/
theorem agree [Infinite K] [Fintype ι] {M : Family d L} {T : Subspaces d L}
    (hm : AlgebraicIndependent K (values M)) (ht : keeps M T)
    (he : euler (ranks T) (asInt d - ranks T) = 0) (σ τ : L ≃ₐ[K] L)
    (h : ∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (values M))) z → τ z = σ z)
    (v : ArmVertex ι n) : conjugatePlane τ (T v) = conjugatePlane σ (T v) := by
  obtain ⟨g, X, hx⟩ := Chart.exists_chart K T
  have hp : keeps M (g.spaces X) := hx.symm ▸ ht
  have hn : 0 ≤ ranks T := fun _ => Int.natCast_nonneg _
  have ha := (g.generic_parameters hm hn he hp).2
  have e : (X v).map τ.toAlgHom = (X v).map σ.toAlgHom :=
    Matrix.ext fun i j => h _ (ha (.inl ⟨v,i,j⟩))
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  rw [conjugatePlane_eq_fieldImage, conjugatePlane_eq_fieldImage]
  exact ((g.gauge v).plane_map (X v) τ.toAlgHom).symm.trans
    ((congrArg (g.gauge v).plane e).trans ((g.gauge v).plane_map (X v) σ.toAlgHom))

end Block

end ThreePlane.Exchange
