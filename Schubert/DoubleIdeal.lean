module

public import Schubert.LinearSlice
public import Schubert.OrderLocal

@[expose] public section

/-! # Ideals of polynomial fibers and their images in local charts -/

noncomputable section
namespace Schubert.Double
open Jet MvPolynomial IsLocalRing

variable {K σ τ : Type*} [Field K] (x : σ → K)
    (F : τ → MvPolynomial σ K) (y : τ → K)

def equations (i : τ) := F i - C (y i)

def fiberIdeal := Ideal.span (Set.range (equations F y))

theorem field_kernel :
    RingHom.ker (evalK y).toRingHom = fiberIdeal X y := by
  apply le_antisymm
  · let q := Ideal.Quotient.mk (fiberIdeal X y)
    have eq : q = q.comp (C.comp (evalK y).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [evalK]
      · intro i
        change q (X i) = q (C (evalK y (X i)))
        rw [show evalK y (X i) = y i from aeval_X _ _]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
          (Ideal.subset_span ⟨i,rfl⟩)
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [eq,RingHom.comp_apply,RingHom.comp_apply,show (evalK y).toRingHom p = 0 from hp,
      map_zero,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change evalK y (equations X y i) = 0
    simp [equations,evalK]

theorem fiber_eq_map :
    (RingHom.ker (evalK y).toRingHom).map (aeval F :
      MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toRingHom = fiberIdeal F y := by
  rw [field_kernel,fiberIdeal,Ideal.map_span,← Set.range_comp]
  apply congrArg (fun t => Ideal.span (Set.range t))
  funext i
  change aeval F (X i - C (y i)) = _
  rw [map_sub,aeval_X,aeval_C]
  rfl

theorem slice_le [Fintype τ] [DecidableEq τ] (P : (τ → K) →ₗ[K] (τ → K)) :
    Ideal.span (Set.range (constraints P F y)) ≤ fiberIdeal F y := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))

theorem fiber_le (base : ∀ i, evalK x (F i) = y i) :
    fiberIdeal F y ≤ RingHom.ker (evalK x).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change evalK x (F i - C (y i)) = 0
  rw [map_sub,base]
  simp [evalK]

/-- The extended maximal ideal is the actual fiber ideal in the
localized source chart. No radical is taken. -/
theorem extended_maximal {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ K)}
    (hI : I ≤ RingHom.ker (evalK x).toRingHom)
    (hJ : J ≤ RingHom.ker (evalK y).toRingHom)
    (φ : LocalRingAt _ _ hJ →+* LocalRingAt _ _ hI)
    (hφ : ∀ p, φ (localMap _ _ hJ p) = localMap _ _ hI (aeval F p)) :
    (maximalIdeal (LocalRingAt _ _ hJ)).map φ = (fiberIdeal F y).map (localMap _ _ hI) := by
  rw [← local_map_ker _ _ hJ,← fiber_eq_map,Ideal.map_map,Ideal.map_map]
  exact congrArg (fun g => (RingHom.ker (evalK y).toRingHom).map g) (RingHom.ext hφ)

theorem direction_survives {I : Ideal (MvPolynomial σ K)}
    (hI : I ≤ RingHom.ker (evalK x).toRingHom)
    (sub : I ≤ fiberIdeal F y) (base : ∀ i, evalK x (F i) = y i)
    (f : MvPolynomial σ K) (hf : evalK x f = 0) (u : σ → K)
    (hu : vector x u F = 0) (df : evalK x (diff u f) ≠ 0) :
    localMap _ _ hI f ∉ (fiberIdeal F y).map (localMap _ _ hI) := by
  rw [local_mem_iff,sup_eq_right.mpr sub]
  rintro ⟨r,hr,h⟩
  have zero (i : τ) : evalK x (equations F y i) = 0 :=
    fiber_le x F y base (Ideal.subset_span ⟨i,rfl⟩)
  have der (i : τ) : evalK x (diff u (equations F y i)) = 0 := by
    rw [equations,map_sub,derivation_C,sub_zero]
    exact congrFun hu i
  exact Jet.first (evalK x) (diff u) _ f zero der hf df r hr
    ((le_sup_left : fiberIdeal F y ≤ fiberIdeal F y ⊔ (RingHom.ker (evalK x).toRingHom)^2) h)

end Schubert.Double
