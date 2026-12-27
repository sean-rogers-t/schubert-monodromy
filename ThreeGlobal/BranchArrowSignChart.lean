module

public import ThreeGlobal.BranchArrowSignObstacle

/-!
# The quadratic obstruction at a reduced collision

The two generic graphs in the collision identify the mixed tuple
with the special graph parameters. Use the corresponding common
vertical complement to transfer the obstruction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

open ThreePlane.Affine Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {r : VectorZ ι n} {ar a : ι → Arrows n L}

namespace PacketChart

variable (g : PacketChart K r)

def graphRead (L : Type) [Field L] [Algebra K L] (v : ArmVertex ι n) :
    Matrix (Fin (g.inside v)) (Fin (armDim v)) L :=
  ((g.gauge v).toChart L).submatrix (Sum.inl ∘ g.inIndex v) id

def graphProjection (X : g.Graphs L) : Changes ι n L :=
  fun v => g.inc X v * g.graphRead L v

theorem graph_left (X : g.Graphs L) (v) : g.graphRead L v * g.inc X v = 1 := by
  rw [graphRead, inc, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ← Matrix.mul_assoc, Gauge.to_of, Matrix.one_mul]
  change (1 : Matrix (g.Dom v) (g.Dom v) L).submatrix (g.inIndex v) (g.inIndex v) = 1
  exact submatrix_one_equiv _

theorem graph_read (X : g.Graphs L) (v) (x) :
    g.graphRead L v *ᵥ (g.graphProjection X v *ᵥ x) = g.graphRead L v *ᵥ x := by
  rw [graphProjection, ← mulVec_mulVec, mulVec_mulVec _ (g.graphRead L v), g.graph_left, one_mulVec]

theorem graph_mem (X : g.Graphs L) (v) (x) : g.graphProjection X v *ᵥ x ∈ g.packet X v := by
  rw [← g.inc_range, graphProjection, ← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem graph_fix (X : g.Graphs L) (v) (x) (hx : x ∈ g.packet X v) :
    g.graphProjection X v *ᵥ x = x := by
  rw [← g.inc_range] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [graphProjection, ← mulVec_mulVec, mulVecLin_apply, mulVec_mulVec _ (g.graphRead L v), g.graph_left, one_mulVec]

theorem graph_comp (X Y : g.Graphs L) (v) (x) :
    g.graphProjection X v *ᵥ (g.graphProjection Y v *ᵥ x) = g.graphProjection X v *ᵥ x := by
  change (g.inc X v * g.graphRead L v) *ᵥ _ = (g.inc X v * g.graphRead L v) *ᵥ _
  rw [← mulVec_mulVec, g.graph_read, mulVec_mulVec]

theorem graph_vertical (X : g.Graphs L) (v) (x) :
    g.graphProjection X v *ᵥ x = 0 ↔ g.graphRead L v *ᵥ x = 0 := by
  rw [graphProjection, ← mulVec_mulVec]
  exact (g.inc_injective X v).eq_iff' (map_zero _)

theorem graph_vertical_constant (X : g.Graphs L) (D : Derivation K L L)
    (v) (x) (hx : g.graphProjection X v *ᵥ x = 0) :
    g.graphProjection X v *ᵥ (D ∘ x) = 0 := by
  rw [g.graph_vertical] at hx ⊢
  have h := derivative_mulVec D (g.graphRead L v) x
  have hd : (g.graphRead L v).map D = 0 := Matrix.ext fun _ _ => D.map_algebraMap _
  rw [hx, hd, Matrix.zero_mulVec, add_zero] at h
  rw [← h]
  exact funext fun _ => map_zero _

theorem twin (X Y : g.Graphs L) (hx : preserved ar (g.packet X))
    (hy : preserved ar (g.packet Y)) (h : preserved a (g.packet X))
    (he : g.mixedTuple (g.parameters X ar) (g.parameters Y ar) = g.parameters X a) :
    Twin ar a (g.packet X) (g.packet Y) (g.graphProjection X) (g.graphProjection Y) ∧
    ∀ b x, g.graphProjection X (armSource b) *ᵥ x = 0 → matrixOf a b *ᵥ x = matrixOf ar b *ᵥ x := by
  have hw (b) : g.quotient X ar b = g.quotient X a b :=
    Matrix.ext fun i j => congrFun he (.inr ⟨b, .inr (.inl (g.outIndex _ i, g.outIndex _ j))⟩)
  have hu (b) : g.restriction Y ar b = g.restriction X a b :=
    Matrix.ext fun i j => congrFun he (.inr ⟨b, .inl (g.inIndex _ i, g.inIndex _ j)⟩)
  refine ⟨⟨hx, hy, h, g.graph_mem X, g.graph_mem Y, g.graph_fix X, g.graph_fix Y,
    g.graph_comp X Y, g.graph_comp Y X, ?_, ?_⟩, ?_⟩
  · intro b x
    rw [← g.proj_kernel, LinearMap.mem_ker, mulVecLin_apply, Matrix.mulVec_sub,
      mulVec_mulVec, mulVec_mulVec, g.quotient_commutes h, g.quotient_commutes hx, hw, sub_self]
  · intro b x hx'
    rw [← g.inc_range] at hx'
    obtain ⟨u,rfl⟩ := hx'
    have e (v) (z) : g.graphProjection Y v *ᵥ (g.inc X v *ᵥ z) = g.inc Y v *ᵥ z := by
      rw [mulVec_mulVec, graphProjection, Matrix.mul_assoc, g.graph_left, Matrix.mul_one]
    rw [mulVecLin_apply, e, mulVec_mulVec _ (matrixOf a b), g.restriction_commutes h, ← mulVec_mulVec, e,
      mulVec_mulVec _ (matrixOf ar b), g.restriction_commutes hy, hu,
      mulVec_mulVec]
  intro b x hx'
  let i := g.gauge (armSource b)
  let j := g.gauge (armTarget b)
  let M := i.arrow j (matrixOf ar b)
  let N := i.arrow j (matrixOf a b)
  have hb : M.toBlocks₁₂ = N.toBlocks₁₂ :=
    Matrix.ext fun x y => congrFun he (.inr ⟨b,.inr (.inr (x,y))⟩)
  have hv : M.toBlocks₂₂ - X (armTarget b) * M.toBlocks₁₂ =
      N.toBlocks₂₂ - X (armTarget b) * N.toBlocks₁₂ :=
    Matrix.ext fun x y => congrFun he (.inr ⟨b,.inr (.inl (x,y))⟩)
  rw [hb] at hv
  have hd := sub_left_injective hv
  have e : i.toChart L *ᵥ x = Sum.elim (0 : i.vertex.Dom → L)
      ((i.toChart L *ᵥ x) ∘ Sum.inr) := by
    rw [g.graph_vertical] at hx'
    funext k
    rcases k with u | u
    · obtain ⟨z,rfl⟩ := (g.inIndex (armSource b)).surjective u
      exact congrFun hx' z
    rfl
  rw [← i.unarrow_arrow j (matrixOf a b), ← i.unarrow_arrow j (matrixOf ar b)]
  change i.unarrow j N *ᵥ x = i.unarrow j M *ᵥ x
  rw [Gauge.unarrow, Gauge.unarrow, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, e]
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_mulVec, fromBlocks_mulVec,
    show Sum.elim (0 : i.vertex.Dom → L) ((i.toChart L *ᵥ x) ∘ Sum.inr) ∘ Sum.inl = 0 from rfl,
    Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, hb, hd]

variable {Ω R : Type} [Field Ω] [CommRing R] [Algebra K Ω] [Algebra K R]
  [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed Ω] [IsDomain R] {A : ι → Arrows n Ω}

theorem collision_obstruction (q : Problem K ar r)
    (X Y : g.Graphs L) (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (rx : rk (g.packet X) = r) (ry : rk (g.packet Y) = r)
    (ne : g.packet X ≠ g.packet Y)
    (U : g.Graphs Ω) (ht : (entryIdeal K (entries A)).height = 1)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] Ω) (i : L →ₐ[K] Ω)
    (V W : g.Slot → R)
    (hv : j ∘ V = g.parameters X ar) (hw : j ∘ W = g.parameters Y ar)
    (ev : ρ ∘ V = g.parameters U A) (ew : ρ ∘ W = g.parameters U A)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries A) :
    ∃ Z : Changes ι n Ω,
      (∀ b, deltaAt A Z b ∈ stable (g.packet U (armSource b)) (g.packet U (armTarget b))) ∧
      (fun b => Z (armTarget b) * deltaAt A Z b) ∉ attained A (g.packet U) := by
  obtain ⟨hu,crit,_,hk⟩ := g.collision_critical q X Y hx hy rx ry ne U ht j hj ρ i
    V W hv hw ev ew x ex ey
  obtain ⟨σ, hσ⟩ := Moving.move_tuple_of_ker ((entryIdeal_map _ i).trans hk)
  let f := σ.toAlgHom.comp i
  let a := unpack (f ∘ entries ar)
  have ea : f ∘ entries ar = entries a := (entries_unpack _).symm
  have ha : AlgebraicIndependent K (entries a) := ea ▸ q.free.map (f := f) f.injective.injOn
  let F (T : g.Graphs L) : g.Graphs Ω := fun v => (T v).map f
  have hF (T : g.Graphs L) : f ∘ g.parameters T ar = g.parameters (F T) a :=
    g.ringParameters_map T (entries ar) f ea
  have keep (T : g.Graphs L) (h : preserved ar (g.packet T)) : Balanced a (g.packet (F T)) := by
    refine ⟨g.keep_of_recover _ ?_, ?_⟩
    · rw [← hF, g.recover_map, g.recover_parameters h, ea]
    rw [← g.rank_inside (F T), g.rank_inside X, rx, q.zero]
  have hX : F X = U := by
    funext v
    exact Matrix.ext fun i j => hσ (.inl ⟨v,i,j⟩)
  have e : f ∘ g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.parameters U A := funext hσ
  have ex := keep X hx
  rw [g.mixed_map, hF, hF, hX] at e
  rw [hX] at ex
  obtain ⟨h, hs⟩ := g.twin U (F Y) ex.keep (keep Y hy).keep hu e
  exact ⟨_, h.tangent, h.obstruction ha ex (keep Y hy) (g.graph_vertical_constant U) hs crit⟩

end PacketChart

end ThreePlane.Exchange
