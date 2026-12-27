module

public import ThreeGlobal.RankObstructionGauge

/-!
# Certifying the orbit codimension by finite witnesses

A family W supplements the orbit differential if their sum spans
the whole arrow space. This condition persists under any specialization
that also carries the finitely many witnesses.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

def Supplements (M W : Family a L) : Prop :=
  ∀ U : Family a L, ∃ (X : VertexMaps a a L) (t : L), delta M M X + t • W = U

theorem supplements_zero {M : Family a L} : Supplements M 0 ↔ Rigid M := by
  simp [Supplements,Rigid,Function.Surjective]

private def basic (i : Index a) : Family a L := by
  classical
  exact fun e => Matrix.of fun r s => if (⟨e,r,s⟩ : Index a) = i then 1 else 0

private theorem basic_apply (i : Index a) (e r s) [DecidableEq (Index a)] :
    basic (L := L) i e r s = if (⟨e,r,s⟩ : Index a) = i then 1 else 0 := by
  unfold basic
  rw [Matrix.of_apply]
  split <;> simp_all

variable [Fintype ι]

theorem Schur.supplement {M : Family a L} (h : Schur M) (ha : Live a)
    (hq : 0 ≤ euler (asInt a) (asInt a)) : ∃ W, Supplements M W := by
  by_cases r : Rigid M
  · exact ⟨0,supplements_zero.mpr r⟩
  let S := LinearMap.range (delta M M)
  have n : S ≠ ⊤ := mt LinearMap.range_eq_top.mp r
  obtain ⟨W,_,hw⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr n)
  have lt : S < S ⊔ L ∙ W := lt_of_le_of_ne le_sup_left (by
    intro eq
    exact hw (eq.symm ▸ (show W ∈ S ⊔ L ∙ W from
      (le_sup_right : L ∙ W ≤ S ⊔ L ∙ W) (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩))))
  let T := S ⊔ L ∙ W
  have rt : T = ⊤ := by
    have h₁ : finrank L S < finrank L T := Submodule.finrank_lt_finrank_of_lt lt
    have h₂ : finrank L T ≤ finrank L (Family a L) := T.finrank_le
    have h₃ : finrank L S + 1 = finrank L (VertexMaps a a L) := h.finrank_range ha
    rw [finrank_delta M M] at hq
    change 0 ≤ (finrank L (VertexMaps a a L) : ℤ) - finrank L (Family a L) at hq
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm h₂ (le_trans (Int.ofNat_le.mp (sub_nonneg.mp hq)) (h₃ ▸ h₁))
  refine ⟨W,fun U => ?_⟩
  have hu : U ∈ T := rt.symm ▸ Submodule.mem_top
  obtain ⟨_,⟨X,rfl⟩,Z,hz,eq⟩ := Submodule.mem_sup.mp hu
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨X,t,eq⟩

private theorem supplements_of_basic {M W : Family a L}
    (h : ∀ i : Index a, ∃ (X : VertexMaps a a L) (t : L),
      delta M M X + t • W = basic i) : Supplements M W := by
  classical
  choose X t ht using h
  intro U
  refine ⟨∑ i, values U i • X i,∑ i, values U i * t i,?_⟩
  rw [map_sum,Finset.sum_smul,← Finset.sum_add_distrib]
  simp only [map_smul,mul_smul,← smul_add,ht]
  funext e
  ext r s
  rw [Finset.sum_apply,Matrix.sum_apply,Finset.sum_eq_single (⟨e,r,s⟩ : Index a)]
  · simp [basic_apply,values]
  · intro i _ hi
    simp [basic_apply,Ne.symm hi]
  simp

omit [Fintype ι] in
private theorem transport_basic {K : Type} [Field K] [Algebra K L]
    {R : Type} [CommRing R] [Algebra K R] (f j : R →ₐ[K] L) (hj : Function.Injective j)
    (M W : Family a R) (X : VertexMaps a a R) (t : R) (i : Index a)
    (h : delta (fun e => (M e).map j) (fun e => (M e).map j)
      (fun v => (X v).map j) + j t • (fun e => (W e).map j) = basic i) :
    delta (fun e => (M e).map f) (fun e => (M e).map f)
      (fun v => (X v).map f) + f t • (fun e => (W e).map f) = basic i := by
  classical
  funext e
  ext r s
  let u := (X (armTarget e) * M e - M e * X (armSource e)) r s + t * W e r s
  have he := congrArg (fun A => A e r s) h
  simp only [Pi.add_apply, delta_apply, Matrix.add_apply,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul,basic_apply,← Matrix.map_mul,← Matrix.map_sub _ (map_sub j),Matrix.map_apply,
    ← map_mul,← map_add] at he
  have hu : u = if (⟨e,r,s⟩ : Index a) = i then 1 else 0 := hj (he.trans (by
    split <;> simp))
  simp only [Pi.add_apply, delta_apply, Matrix.add_apply,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul,basic_apply,← Matrix.map_mul,← Matrix.map_sub _ (map_sub f),Matrix.map_apply,
    ← map_mul,← map_add]
  exact (congrArg f hu).trans (by split <;> simp)

theorem Supplements.witnesses {M W : Family a L} (h : Supplements M W)
    (K : Type) [Field K] [Algebra K L] :
    ∃ S : Set L, S.Finite ∧ Set.range (values M) ⊆ S ∧ Set.range (values W) ⊆ S ∧
      ∀ (R : Subalgebra K L), S ⊆ R → ∀ (f : R →ₐ[K] L) (P Q : Family a R),
        (∀ e, (P e).map R.val = M e) → (∀ e, (Q e).map R.val = W e) →
        Supplements (fun e => (P e).map f) (fun e => (Q e).map f) := by
  classical
  choose X t ht using fun i : Index a => h (basic i)
  let u : Index a × FrameIndex a → L := fun i => X i.1 i.2.1 i.2.2.1 i.2.2.2
  refine ⟨Set.range (values M) ∪ Set.range (values W) ∪ Set.range t ∪ Set.range u,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _),
    fun _ hz => .inl (.inl (.inl hz)),fun _ hz => .inl (.inl (.inr hz)),?_⟩
  intro R le f P Q hp hq
  apply supplements_of_basic
  intro i
  let Z : VertexMaps a a R := fun v => Matrix.of (fun r s =>
    ⟨X i v r s,le (.inr ⟨(i,⟨v,r,s⟩),rfl⟩)⟩)
  let z : R := ⟨t i,le (.inl (.inr ⟨i,rfl⟩))⟩
  refine ⟨_,_,transport_basic f R.val Subtype.val_injective P Q Z z i ?_⟩
  rw [funext hp,funext hq]
  exact ht i

end ThreePlane.Exchange.Obstruction
