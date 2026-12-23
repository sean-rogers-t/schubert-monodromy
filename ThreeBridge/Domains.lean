module

public import ThreeBridge.Detects

/-!
The same localized polynomial ring reaches every local solution on a
divisor. Positive generic degree supplies the nonempty test family.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open Matrix MvPolynomial Schubert.Descent IsLocalRing AlgebraicGeometry CategoryTheory
open ThreePlane.Trait Cover

variable {D A K L ι : Type} [CommRing D] [CommRing A] [Field K] [Field L]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

namespace Big


variable [CharZero K] [Fintype ι]

theorem exists_test (shape : Shape a n m) (hk : k ≤ n)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1)
    [Surjective (schubertMap K n m a)] :
    ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (d : Pol K ι n k →+* A),
      Test hk a m b.asIdeal A d := by
  let M := universalRows K n a m
  let h : Closed.Compatible (rule M) := compatible M
  obtain ⟨x,hx⟩ := (schubertMap K n m a).surjective b
  let A := ((family M m).presheaf.stalk x).carrier
  let v := Spec.preimage ((family M m).fromSpecStalk x ≫ projection M m)
  have hv : Spec.map v = (family M m).fromSpecStalk x ≫ projection M m := Spec.map_preimage _
  have he : Spec.map v (closedPoint A) = b := by
    rw [hv]
    exact (congrArg (projection M m) Scheme.fromSpecStalk_closedPoint).trans hx
  have hp : RingHom.ker ((residue A).comp v.hom) = b.asIdeal := by
    rw [← he]
    change _ = (maximalIdeal A).comap v.hom
    ext t
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, Ideal.mem_comap]
  let w : Closed.Lifts h m v.hom := ⟨(family M m).fromSpecStalk x, hv.symm⟩
  obtain ⟨d,hd,_⟩ := witness shape hk ht v.hom hp (Closed.plane h m w.val)
    ((equations_bot _ _).mp (Closed.plane_cut h m v.hom w))
  exact ⟨A, inferInstance, inferInstance, d, hd⟩

end Big

open Big

variable [CharZero K] [Fintype ι]

/-- No bound on the rank k is needed for simultaneous parametrization. -/
theorem schubert_parametrized (shape : Shape a n m)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1) :
    Parametrized (schubertMap K n m a) b := by
  have inj : Function.Injective (algebraMap (CellRing K ι n)
      (AlgebraicClosure (CellField K ι n))) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj shape.size (generic_rows K n m a) positive
  have hk : k ≤ n := by have := shape.size; omega
  obtain ⟨D,_,_,_,j,hl,hd⟩ := detector (Test hk a m b.asIdeal) (exists_test shape hk b ht)
  have h : Detects hk a m b.asIdeal j := hd
  obtain ⟨u,hu,ha,hv⟩ := h.base
  obtain ⟨P,hx⟩ := front_plane shape.size hk h.t
  apply parametrized_of_planes (universalRows K n a m) b u P hu
  · rw [← hx, cellRows_base]
    exact ha.rowCuts shape
  intro A _ _ v hp Q hc
  obtain ⟨d,htest,hq,hc',he⟩ := Big.witness shape hk ht v hp Q hc
  obtain ⟨f,rfl⟩ := hl A d htest
  refine ⟨f, hv A f htest v hc' he, Grass.raw_injective ?_⟩
  rw [← raw_matrix_map hx f]
  exact hq

end ThreePlane.Bridge
