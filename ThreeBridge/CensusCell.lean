module

public import ThreeBridge.CensusExtension
public import ThreeBridge.CensusUniversal

/-!
# Descent of the count and branch test to the given geometric flags

The independent upper entries can be removed from the conclusions.
When the original field is algebraically closed, the original flags
give both the same number of planes and the same infinitesimal test.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Frame ThreePlane.Trait Cover
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical

variable {K L ι : Type} [Field K] [Field L] [IsAlgClosed L] {k n m : ℕ}
    {a : ι → Fin k → ℕ}

section Extension

variable {R E : Type} [CommRing R] [Field E] [IsAlgClosed E] [Algebra L E]
    {M : ArrayRows ι k n R} {g : ι → Frame L (Fin n)} {g' : ι → Frame E (Fin n)}

/-- Finiteness of the geometric solutions after any field extension
suffices for point and tangent comparison. -/
theorem geometric_extension (f : R →+* L) (hn : n = k + m)
    (hs : AtFlags M (Spec.map (CommRingCat.ofHom f)) g a m)
    (he : AtFlags M (Spec.map (CommRingCat.ofHom ((algebraMap L E).comp f))) g' a m)
    (hf : Finite ↥(solutions g' a m)) :
    Nonempty (↥(solutions g a m) ≃ ↥(solutions g' a m)) ∧
      (Branch (projection M m) (Spec.map (CommRingCat.ofHom f)) ↔
       Branch (projection M m) (Spec.map (CommRingCat.ofHom ((algebraMap L E).comp f)))) := by
  let b := affine_prime f
  obtain ⟨al, hlocal, hp⟩ := affine_special f
  let : Algebra (Ring b) E := ((algebraMap L E).comp (algebraMap (Ring b) L)).toAlgebra
  have : IsScalarTower (Ring b) L E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap (Ring b) E) :=
    RingHom.isLocalHom_comp (algebraMap L E) (algebraMap (Ring b) L)
  have hpe : point b E = Spec.map (CommRingCat.ofHom ((algebraMap L E).comp f)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hp]
    unfold point
    rw [IsScalarTower.algebraMap_eq (Ring b) L E, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]
  rw [← hpe] at he ⊢
  rw [← hp] at hs ⊢
  have := isFinite_stalk_of_finite_lifts (projection M m) b (L := E)
    ((fieldLifts he hn).finite_iff.mpr hf)
  obtain ⟨S, _, _, fin, ⟨C⟩⟩ := Trait.affine (projection M m) b
  exact ⟨⟨((genericPlanes C hs hn).symm.trans (pointsTower b S L E)).trans
    (genericPlanes C he hn)⟩, branch_tower C⟩

end Extension

variable [Algebra K L] {x : ↥(strictIndices ι n) → L}

theorem cell_extension (hn : n = k + m)
    (hf : Finite ↥(solutions (cellFrame (extendCell x)) a m)) :
    Nonempty (↥(solutions (cellFrame (cellOver L x)) a m) ≃
      ↥(solutions (cellFrame (extendCell x)) a m)) ∧
      (Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
        FlagBranch K a m x) :=
  geometric_extension (aeval (R := K) x).toRingHom hn
    (specRows _ (rowSpans_aeval x a m)) (special_rows K x a m) hf

variable [CharZero K] [Fintype ι] (shape : Shape a n m)

section Independent

/-- The freely completed independent flag cell is unbranched in every rank. -/
theorem independent_cell (shape : Shape a n m) (hi : AlgebraicIndependent K x) :
    Finite ↥(solutions (cellFrame (cellOver L x)) a m) ∧
      ¬ Branch (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) := by
  let t := extendCell x
  have ht : AlgebraicIndependent K t := extendCell_independent hi
  have hd : ∀ i j, t (i,j,j) ≠ 0 := fun _ _ => ht.ne_zero _
  have he : flagEntries (mixed t hd) = mixEntries t := by
    funext ⟨i,j,r⟩
    exact mixed_apply t hd i j r
  have hmix : AlgebraicIndependent K (flagEntries (mixed t hd)) := by
    rw [he]
    apply entries_independent_of_full_trdeg
    rw [unmix_field K hd]
    exact entries_trdeg_lower_bound (x := t) id ht
  have d : Divisorial K (mixed t hd) :=
    divisorial_of_independent_selection id (Nat.le_succ _) hmix
  have reg (P) (h : Solution (mixed t hd) a m P) : ¬ Critical P (steps (mixed t hd) a m) :=
    ((h.transverse_iff_exact_noncritical shape).mp (independent_transverse hmix a m P)).2
  have hf : (solutions (mixed t hd) a m).Finite :=
    (regular_finite shape d).subset fun P h => ⟨h,reg P h⟩
  have hs := cell_mixed_steps hd a m
  have ext := cell_extension (K := K) shape.size
    (hf.subset (fun _ h => (solution_change hs).mp h)).to_subtype
  refine ⟨ext.1.some.finite_iff.mpr (hf.subset (fun _ h => (solution_change hs).mp h)).to_subtype,
    fun hb => ?_⟩
  obtain ⟨P,h,c⟩ := (branch_iff (atFlags_change hs (special_rows K x a m)) shape d hf).mp
    (ext.2.mp hb)
  exact reg P h c

/-- Generic finiteness and absence of infinitesimal branching use neither
the existence of a solution nor a restriction on the rank. -/
theorem geometric_cell_finite (K : Type) [Field K] [CharZero K] (shape : Shape a n m) :
    Finite ↥(solutions (geometricCell K ι n) a m) ∧
      ¬ Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom
        (algebraMap (CellRing K ι n) (AlgebraicClosure (CellField K ι n))))) := by
  let F := CellField K ι n
  let E := AlgebraicClosure F
  let f := IsScalarTower.toAlgHom K F E
  let u := f ∘ cellVariables K ι n
  have hi : AlgebraicIndependent K u := (cellVariables_independent K ι n).map f.injective.injOn
  have he : geometricCell K ι n = cellFrame (cellOver E u) := by
    apply cellFrame_congr
    intro t
    rw [cellOver_strict, cellOver_strict, Algebra.algebraMap_self_apply]
    rfl
  have hy : (aeval (R := K) u).toRingHom = algebraMap (CellRing K ι n) E := by
    ext
    · rename_i c
      change aeval (R := K) u (C c) = algebraMap (CellRing K ι n) E (C c)
      rw [aeval_C]
      exact IsScalarTower.algebraMap_apply K (CellRing K ι n) E c
    · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        IsScalarTower.algebraMap_apply (CellRing K ι n) F E]
      rfl
  have result := independent_cell shape hi
  rw [← he, hy] at result
  exact result

end Independent


section HeightOne

variable (hk : k ≤ 3) (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)

include shape hk positive ht

theorem cell_specialization :
    Nonempty (↥(solutions (cellFrame (cellOver L x)) a m) ≃
      ↥(solutions (cellFrame (extendCell x)) a m)) ∧
      (Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
        FlagBranch K a m x) :=
  cell_extension shape.size (Nat.card_pos_iff.mp (special_solutions_pos shape hk positive ht)).2

/-- The count and branch comparison directly over the original closed field. -/
theorem cell_comparison :
    FiberComparison (Nat.card ↥(solutions (geometricCell K ι n) a m))
      (Nat.card ↥(solutions (cellFrame (cellOver L x)) a m))
      (Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))
      (IsIntegral (SchubertIncidence K n m a) ∨
        Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom)) := by
  obtain ⟨⟨e⟩,hb⟩ := cell_specialization shape hk positive ht
  rw [Nat.card_congr e, hb]
  exact universal_comparison shape hk positive ht

theorem cell_census
    (h : IsIntegral (SchubertIncidence K n m a) ∨
      Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom)) :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) +
        if Branch (schubertMap K n m a)
            (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) then 1 else 0 :=
  (cell_comparison shape hk positive ht).eq h

/-- Taking the branch hypothesis over the original algebraically closed
field suffices to get the transposition. -/
theorem cell_branch_swap
    (param : Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom))
    (hb : Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) :=
  parameter_branch_swap shape hk positive ht param ((cell_specialization shape hk positive ht).2.mp hb)

end HeightOne
end ThreePlane.Bridge
