module

public import ThreePlane.Exclude

/-!
Generic-point differentiation. On V = Lⁿ take a derivation of the
coefficient field L and apply it coordinatewise. A connection suffices
here, so the argument does not depend on a choice of coordinates.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Connection along one scalar derivation. Only the displayed Leibniz
rule and additivity are needed. -/
structure Connection (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  scalar : F →+ F
  vec : V →+ V
  product : ∀ a b, scalar (a * b) = scalar a * b + a * scalar b
  rule : ∀ a x, vec (a • x) = scalar a • x + a • vec x

namespace Connection

variable (D : Connection F V)

/-- Intrinsic meaning of the logarithmic velocity of a subspace. -/
def Moves (P : Submodule F V) (Y : End F V) : Prop :=
  ∀ x ∈ P, D.vec x - Y x ∈ P

lemma moves_top (Y : End F V) : D.Moves ⊤ Y := fun _ _ => Submodule.mem_top

lemma moves_zero (P : Submodule F V) (Y : End F V) (h : D.Moves P Y)
    (hy : ∀ x ∈ P, Y x ∈ P) : ∀ x ∈ P, D.vec x ∈ P := by
  intro x hx
  simpa using P.add_mem (h x hx) (hy x hx)

/-- Induced derivative of a covector. The scalar derivative need not be
F-linear. Cancellation of the two Leibniz terms gives F-linearity. -/
def covector (f : Dual F V) : Dual F V where
  toFun x := D.scalar (f x) - f (D.vec x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a x := by
    change D.scalar (f (a • x)) - f (D.vec (a • x)) =
      a • (D.scalar (f x) - f (D.vec x))
    have deriv : D.scalar (a • f x) = D.scalar a • f x + a • D.scalar (f x) := by
      exact D.product a (f x)
    rw [map_smul, deriv, D.rule, map_add, map_smul, map_smul, smul_sub]
    abel

lemma annihilator {P : Submodule F V} {Y : End F V} {f : Dual F V}
    (hy : D.Moves P Y) (hf : ∀ x ∈ P, f x = 0) {x : V} (hx : x ∈ P) :
    D.covector f x + f (Y x) = 0 := by
  have h := hf _ (hy x hx)
  rw [map_sub] at h
  change D.scalar (f x) - f (D.vec x) + f (Y x) = 0
  rw [hf x hx, map_zero, sub_eq_zero.mp h, zero_sub, neg_add_cancel]

lemma incidence {H P : Submodule F V} {X Y : End F V}
    (hx : D.Moves H X) (hy : D.Moves P Y) :
    ∀ v ∈ H ⊓ P, (X - Y) v ∈ H ⊔ P := by
  intro v hv
  have hy' : D.vec v - Y v ∈ H ⊔ P := (le_sup_right : P ≤ H ⊔ P) (hy _ hv.2)
  have hx' : D.vec v - X v ∈ H ⊔ P := (le_sup_left : H ≤ H ⊔ P) (hx _ hv.1)
  change X v - Y v ∈ H ⊔ P
  rw [show X v - Y v = D.vec v - Y v - (D.vec v - X v) by abel]
  exact (H ⊔ P).sub_mem hy' hx'

variable [Fintype ι] {H : Submodule F V} {P : ι → Submodule F V}
  {e : V} {φ : ι → Dual F V} {Y : ι → End F V}

lemma jet (d : LineData H P e φ) (hy : ∀ i, D.Moves (P i) (Y i)) :
    Jet P e φ Y (D.vec e) (fun i => D.covector (φ i)) := by
  refine ⟨fun i => hy i _ (d.inP i), ?_, ?_⟩
  · exact fun i _ hv => D.annihilator (hy i) (d.killsP i) hv
  intro x
  change (∑ i, (D.scalar (φ i x) - φ i (D.vec x))) = 0
  rw [Finset.sum_sub_distrib, ← map_sum, d.relation, d.relation, map_zero, sub_zero]

lemma fixed_plane (d : LineData H P e φ) (hx : D.Moves H 0) :
    D.vec e ∈ H ∧ ∀ i, ∀ v ∈ H, D.covector (φ i) v = 0 := by
  constructor
  · simpa using hx e d.inH
  intro i v hv
  simpa using D.annihilator hx (d.killsH i) hv

/-- It suffices to control the velocities of a spanning family. -/
theorem moves_span {s : Set V} {Y : End F V}
    (h : ∀ v ∈ s, D.vec v - Y v ∈ Submodule.span F s) :
    D.Moves (Submodule.span F s) Y := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact h _ hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (Submodule.span F s).add_mem hx hy
  | smul a x hx ih =>
    rw [D.rule, map_smul, add_sub_assoc, ← smul_sub]
    exact (Submodule.span F s).add_mem ((Submodule.span F s).smul_mem _ hx)
      ((Submodule.span F s).smul_mem _ ih)

end Connection

end ThreePlane
