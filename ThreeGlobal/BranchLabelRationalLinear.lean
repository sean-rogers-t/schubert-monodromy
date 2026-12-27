module

public import ThreeGlobal.BranchLabelRationalFree
public import ThreeGlobal.ProfileJacobian

/-!
# Rationality in an affine fiber from tangent directions

A minimal generating subtuple is algebraically independent if each
coefficient-linear motion killing constants can be realized on the
coordinates by a derivation. For an affine system it suffices to lift
motions solving the homogeneous system.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open ThreePlane.Profile Branch Matrix

variable {K L E I J T : Type} [Field K] [Field E] [Field L] [Algebra K L] [Algebra E L]
    [CharZero L]

/-- The velocity condition is imposed only on the given coordinates. -/
def LinearMotions (E : Type) [Field E] [Algebra E L] (x : J → L) : Prop :=
  ∀ f : L →ₗ[E] L, f 1 = 0 → ∃ D : Derivation E L L, ∀ j, D (x j) = f (x j)

variable {x : J → L}

theorem LinearMotions.free [Finite J] (m : LinearMotions E x) :
    ∃ s : Set J, AlgebraicIndependent E (fun i : s => x i) ∧
      ∀ j, x j ∈ coordField E (fun i : s => x i) := by
  let F (s : Set J) := coordField E (fun i : s => x i)
  have mem {s : Set J} {i : J} (h : i ∈ s) : x i ∈ F s :=
    IntermediateField.subset_adjoin E _ ⟨⟨i,h⟩,rfl⟩
  let U : Set (Set J) := {s | ∀ j, x j ∈ F s}
  have univ : Set.univ ∈ U := fun j => mem (Set.mem_univ j)
  obtain ⟨s,hs,hmin⟩ := U.toFinite.exists_minimal ⟨_,univ⟩
  refine ⟨s,?_,hs⟩
  rw [algebraicIndependent_iff_separating_derivations]
  intro i
  let t := s \ {i.val}
  have hn : x i ∉ F t := by
    intro e
    have le : F s ≤ F t := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      by_cases he : j.val = i.val
      · change x j.val ∈ F t
        rwa [he]
      exact mem (show j.val ∈ t from ⟨j.property,he⟩)
    have ht : t ∈ U := fun j => le (hs j)
    exact (hmin ht Set.sdiff_subset i.property).2 rfl
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem
    (show x i ∉ (F t).toSubalgebra.toSubmodule from hn)
  let f := (Algebra.linearMap E L).comp l
  have zero {z : L} (h : z ∈ F t) : f z = 0 := by
    have e : l z = 0 := hk h
    rw [show f z = _ from LinearMap.comp_apply _ _ _,e,map_zero]
  obtain ⟨D,hD⟩ := m f (zero (F t).one_mem)
  refine ⟨D,?_,?_⟩
  · rw [hD]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr hl
  intro j h
  rw [hD]
  exact zero (mem (show j.val ∈ t from ⟨j.property,fun e => h (Subtype.ext e)⟩))

theorem LinearMotions.rational [Finite J] {F : IntermediateField K L} (m : LinearMotions F x)
    {base : I → L} (hb : ∀ i, base i ∈ F) {z : L}
    (hz : z ∈ coordField F x) (ha : IsAlgebraic (coordField K base) z) :
    z ∈ F := by
  obtain ⟨s,h,hs⟩ := m.free
  have le : coordField F x ≤ coordField F (fun i : s => x i) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hs i
  obtain ⟨c,hc⟩ := rational_of_free h (le hz) (algebraic_over_cut hb ha)
  exact hc ▸ c.property

omit [CharZero L] in
theorem linearMotions_of_equations [Fintype J]
    (M : Matrix I J E) (b : I → E)
    (eq : M.map (algebraMap E L) *ᵥ x = algebraMap E L ∘ b)
    (lift : ∀ v : J → L, M.map (algebraMap E L) *ᵥ v = 0 →
      ∃ D : Derivation E L L, ∀ j, D (x j) = v j) :
    LinearMotions E x := by
  intro f hf
  apply lift (f ∘ x)
  funext i
  have rel : ∑ j, M i j • x j = b i • (1 : L) := by
    simp only [Algebra.smul_def,mul_one]
    exact congrFun eq i
  have h := congrArg f rel
  simp only [map_sum,map_smul,hf,smul_zero] at h
  simp only [Algebra.smul_def] at h
  exact h

end ThreePlane.Exchange.Residual
