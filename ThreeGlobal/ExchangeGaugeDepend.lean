module

public import ThreeGlobal.ExchangeGaugeCommon

/-!
# Universal projective dependence

A minor identity at an arbitrary perturbation requires a chart covering
both that mark and the one used for the critical calculation. The two
points need not have the same coefficient field. Only the reference
vector has to be nonzero to deduce acceptance by a vanishing test.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile MvPolynomial

variable {K L E J T ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}

namespace CutField

def Minors {R : Type} [CommRing R] (P Q : MvPolynomial T R) : Prop :=
  ∀ i j, P.coeff i * Q.coeff j = Q.coeff i * P.coeff j

namespace Minors

variable {R S : Type} [CommRing R] [CommRing S] {F G : MvPolynomial T R}
    {P Q : MvPolynomial T L}

theorem map (h : Minors F G) (f : R →+* S) :
    Minors (MvPolynomial.map f F) (MvPolynomial.map f G) := by
  intro i j
  rw [coeff_map,coeff_map,coeff_map,coeff_map,← map_mul,h i j,map_mul]

theorem reflect (f : R →+* S) (hf : Function.Injective f)
    (h : Minors (MvPolynomial.map f F) (MvPolynomial.map f G)) : Minors F G := by
  intro i j
  apply hf
  simpa only [map_mul,coeff_map] using h i j

theorem scalar (h : Minors P Q) (np : P ≠ 0) :
    ∃ t : L, Q = C t * P := by
  obtain ⟨i,hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! bad
    exact np (MvPolynomial.ext _ _ fun k => by rw [bad]; rfl)
  refine ⟨Q.coeff i / P.coeff i,MvPolynomial.ext _ _ fun j => ?_⟩
  rw [coeff_C_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,h i j]

theorem associated (h : Minors P Q) (np : P ≠ 0) (nq : Q ≠ 0) :
    Associated P Q := by
  obtain ⟨t,eq⟩ := h.scalar np
  have ht : t ≠ 0 := fun z => nq (by rw [eq,z,map_zero,zero_mul])
  have unit : IsUnit (C t : MvPolynomial T L) := (isUnit_iff_ne_zero.mpr ht).map C
  exact ⟨unit.unit,(mul_comm _ _).trans eq.symm⟩

theorem of_associated (h : Associated P Q) : Minors P Q := by
  obtain ⟨u,e⟩ := h
  obtain ⟨t,_,ht⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [ht,mul_comm] at e
  intro i j
  rw [← e,coeff_C_mul,coeff_C_mul,mul_left_comm,mul_assoc]

theorem vanish (h : Minors P Q) (np : P ≠ 0) {y : T → L} (z : eval y P = 0) :
    eval y Q = 0 := by
  obtain ⟨_,eq⟩ := h.scalar np
  rw [eq,map_mul,z,mul_zero]

end Minors
end CutField

namespace Block

open CutField Obstruction

/-- The first slot means restriction, the last slot quotient.
All windows and all representations are permitted. -/
def Depends (e : J ≃ Index d ⊕ T) (w : Bool) (p : MvPolynomial J K) (r : VectorZ ι n) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] (N : Family d E) (I : Subspaces d E),
    keeps N I → ranks I = r → ∀ W : Family d E,
    (if w then Obstruction.Window I ⊤ W else Obstruction.Window ⊥ I W) →
    Minors (plug K e (values N) p) (plug K e (values (N+W)) p)

namespace Depends

variable {e : J ≃ Index d ⊕ T} {w : Bool} {p : MvPolynomial J K}
    {A : Subspaces d L} {M N W : Family d L} {y : T → L} {I : Subspaces d L}

theorem of_mark [Infinite K] (h : keeps M A)
    (agree : ∀ (a : Chart K d (ranks A)) (x : a.Slot → L), a.outer x = M →
      (∀ v, (a.gauge v).plane (a.gr x v) = A v) → a.Agrees e w p) :
    Depends e w p (ranks A) := by
  intro E _ _ N I hz hr W hw
  obtain ⟨a,X,Y,hx,hy⟩ := Chart.common K (A := A) rfl hr
  exact (agree a (a.fill X M) (a.outer_fill h hx) hx).perturb a hz (X := Y) hy hw

theorem accepted (h : Depends e w p r) (nz : plug K e (values M) p ≠ 0)
    (z : eval y (plug K e (values M) p) = 0)
    (eq : plug K e (values N) p = plug K e (values M) p)
    (k : keeps N I) (s : ranks I = r) (t : if w then Obstruction.Window I ⊤ W else Obstruction.Window ⊥ I W) :
    eval y (plug K e (values (N+W)) p) = 0 := by
  have m := h L N I k s W t
  rw [eq] at m
  exact m.vanish nz z

end Depends
end Block
end ThreePlane.Exchange
