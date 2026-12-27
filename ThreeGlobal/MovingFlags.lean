module

public import ThreeGlobal.DualFinite
public import ThreeGlobal.MovingField

/-!
# Divisorial frames over a large algebraically closed extension

Extend the field first, then freely choose the upper triangular entries.
The lower entries still evaluate by the original specialization. Finiteness
comes from the height-one stalk, and surjectivity supplies a plane.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.Duality ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait
open AlgebraicGeometry CategoryTheory Cardinal MvPolynomial

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

/-- The height-one finite stalk applies to all frames giving the marked
steps of the specialized row family. -/
theorem solutions_at_flags {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {g : ι → Frame Ω (Fin n)} {y : CellRing K ι n →+* Ω}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (RingHom.ker y).height = 1)
    (hs : AtFlags (universalRows K n a m) (Spec.map (CommRingCat.ofHom y)) g a m) :
    Finite ↥(solutions g a m) ∧ ∃ H, Solution g a m H := by
  have inj : Function.Injective (algebraMap (CellRing K ι n)
      (AlgebraicClosure (CellField K ι n))) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj s.size (generic_rows K n m a) p
  obtain ⟨P, hP⟩ := solutions_nonempty_of_surjective hs s.size
  refine ⟨?_, P, hP⟩
  let b := affine_prime y
  obtain ⟨_, _, he⟩ := affine_special y
  have hf := finite_stalk_all s p b (by rw [affine_prime_ideal]; exact ht)
  rw [← he] at hs
  exact (fieldLifts hs s.size).finite_iff.mp
    ((@isFinite_pullback_iff_finite_lifts _ _ Ω _ _ (Ring b) _
      ((Spec ↧(CellRing K ι n)).toLocallyRingedSpace.isLocalRing b)
      (schubertMap K n m a) _ ((Spec ↧(CellRing K ι n)).fromSpecStalk b)
      (algebraMap (Ring b) Ω) _).mp hf)

/-- Every geometric height-one tuple admits a divisorial choice of frames
over a field of infinite transcendence degree. This represents the original
incidence after extending its field of definition. -/
theorem exists_big_flags (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω) (_ : Algebra K Ω)
      (g : ι → Frame Ω (Fin n)), IsScalarTower K L Ω ∧ ℵ₀ ≤ Algebra.trdeg K Ω ∧
      Divisorial K g ∧ Finite ↥(solutions g a m) ∧ (∃ H, Solution g a m H) ∧
      AtFlags (universalRows K n a m) (Spec.map (CommRingCat.ofHom
        ((algebraMap L Ω).comp (aeval (R := K) x).toRingHom))) g a m := by
  obtain ⟨E, _, _, _, _, _, hbig⟩ := exists_big K L
  let f := IsScalarTower.toAlgHom K L E
  let z := fun i => f (x i)
  have hz : (aeval (R := K) z).ker.height = 1 := by
    unfold z
    rw [← comp_aeval x f]
    exact (congrArg Ideal.height (RingHom.ker_comp_of_injective
      (aeval (R := K) x).toRingHom (f := f.toRingHom) f.injective)).trans ht
  let Ω := GaugeField E ι n
  have big : ℵ₀ ≤ Algebra.trdeg K Ω := by
    rw [← trdeg_add_eq K E]
    exact hbig.trans le_self_add
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨_, hy, hu⟩ := extendCell_spec z hz
  have d := divisorial_of_height_one (lift_cell hy hu)
  have hs := atFlags_change (cell_mixed_steps hu.diagonal a m) (special_rows K z a m)
  obtain ⟨hf, hp⟩ := solutions_at_flags s p (by rw [special_ker, hz]) hs
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, mixed _ hu.diagonal,
    inferInstance, big, d, hf, hp, ?_⟩
  have he : (algebraMap L Ω).comp (aeval (R := K) x).toRingHom = specialMap K z := by
    unfold specialMap z
    rw [← comp_aeval x f, IsScalarTower.algebraMap_eq L E Ω]
    rfl
  rw [he]
  exact hs

end ThreePlane.Moving
