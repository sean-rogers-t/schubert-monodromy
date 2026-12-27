module

public import ThreeGlobal.ProfileDescent

/-!
# Comparing independent flags in different algebraically closed fields

An independent flag tuple embeds the original rational function field.
Extending the embedding to its algebraic closure and descending the
finite incidence identifies all profiles over the two fields.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open AlgebraicGeometry CategoryTheory MvPolynomial
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

variable {K L E ι : Type} [Field K] [Field L] [Field E] {n k m : ℕ}
    {a : ι → Fin k → ℕ}

theorem cell_image (f : E →+* L) (x : ↥(strictIndices ι n) → E) (i : ι) (j r : Fin n) :
    cellFrame (cellOver L (f ∘ x)) i j r = f (cellFrame (cellOver E x) i j r) := by
  rw [cellFrame, cellFrame, basisOfColumns_coe, basisOfColumns_coe, lower, lower]
  split
  next h =>
    have ht : (i,j,r) ∈ strictIndices ι n := h
    rw [cellOver_strict L (f ∘ x) ⟨(i,j,r), ht⟩, cellOver_strict E x ⟨(i,j,r), ht⟩,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
    rfl
  next =>
    split
    · exact (map_one _).symm
    · exact (map_zero _).symm

variable [Algebra K L] [IsAlgClosed L] {x : ↥(strictIndices ι n) → L}

theorem lift_entries (hi : AlgebraicIndependent K x) :
    ∃ f : Generic K ι n →ₐ[K] L,
      f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
        (aeval (R := K) x).toRingHom ∧
      ∀ i j r, cellFrame (cellOver L x) i j r = f (geometricCell K ι n i j r) := by
  let F := CellField K ι n
  let y := aeval (R := K) x
  have hy : Function.Injective y := hi
  let v : F →ₐ[K] L := IsFractionRing.liftAlgHom hy
  let : Algebra F L := v.toRingHom.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algHom v
  let g : Generic K ι n →ₐ[F] L := IsAlgClosed.lift
  let f := g.restrictScalars K
  have hm : f.toRingHom.comp (algebraMap (CellRing K ι n) (Generic K ι n)) =
      y.toRingHom := by
    apply RingHom.ext
    intro p
    change g (algebraMap (CellRing K ι n) (Generic K ι n) _) = _
    rw [IsScalarTower.algebraMap_apply (CellRing K ι n) F, g.commutes]
    exact IsFractionRing.lift_algebraMap hy _
  refine ⟨f,hm,?_⟩
  obtain ⟨t,_,he,ht⟩ := generic_entries K ι n
  have eq : f.toRingHom ∘ t = x := by
    rw [← ht] at hm
    funext i
    have h := DFunLike.congr_fun hm (X i)
    change f (aeval (R := K) t (X i)) = aeval (R := K) x (X i) at h
    rw [aeval_X, aeval_X] at h
    exact h
  intro i j r
  rw [he]
  exact (congrArg (fun b => cellFrame (cellOver L b) i j r) eq.symm).trans
    (cell_image f.toRingHom t i j r)

theorem descend_ordinary [CharZero K] [Fintype ι] (s : Shape a n m)
    (hi : AlgebraicIndependent K x) (P Q : ↥(solutions (cellFrame (cellOver L x)) a m)) :
    ∃ U V : ↥(solutions (geometricCell K ι n) a m),
      profile U V = ordinary (cellFrame (cellOver L x)) a m P.val Q.val := by
  obtain ⟨f,hf,he⟩ := lift_entries hi
  have ht : AtFlags (universalRows K n a m)
      (Spec.map (CommRingCat.ofHom (f.toRingHom.comp (algebraMap (CellRing K ι n)
        (Generic K ι n))))) (cellFrame (cellOver L x)) a m := by
    rw [hf]
    exact specRows _ (rowSpans_aeval x a m)
  have desc := descend_solution f (generic_rows K n m a) ht s.size (geometric_cell_finite K s).1
  obtain ⟨U,hU⟩ := desc P
  obtain ⟨V,hV⟩ := desc Q
  refine ⟨U,V,?_⟩
  rw [← hU, ← hV, ordinary_image f he]
  rfl

end ThreePlane.Profile
