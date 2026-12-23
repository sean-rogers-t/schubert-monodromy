module

public import ThreePlane.ChartLift
public import ThreePlane.Ramification

/-!
First and second coefficients of local algebra maps enter the framed
calculation through ordinary minors, without replacing the fiber by
its reduced support.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F A ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
  [CommRing A] [Algebra L A]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H : Submodule L (Fin n → L)} {π : A →ₐ[L] L} {B : PlaneChart π H}

/-- The ordinary minors imposed on the actual solution plane. -/
def Equations (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (B : PlaneChart π H) : Prop :=
  ∀ i j, B.RankLE (steps g a m i j) (k - (j.val+1))

variable [Fintype ι] {f u : Dual L A} {T : End L (Fin n → L)}

theorem Equations.tangent (b : Equations g a m B)
    (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    (ht : B.Realizes f T) (hd : ∀ x y, f (x*y) = π x * f y + f x * π y) :
    T ∈ vertical (joint H (steps g a m)) := by
  intro i j v hv
  change (T - 0) v ∈ _
  rw [sub_zero]
  have he : B.RankLE (steps g a m i j) (finrank L H - (j.val+1)) := by
    rw [h.1]
    exact b i j
  exact he.first (exact_ranks p d h i j) ht hd v hv

theorem Equations.critical (b : Equations g a m B)
    (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    (ht : B.Realizes f T) (hd : ∀ x y, f (x*y) = π x * f y + f x * π y) (hne : f ≠ 0) :
    CriticalAt H (steps g a m) T :=
  ⟨b.tangent p d h ht hd, fun hh => hne (ht.detect hd hh)⟩

theorem Equations.scalar (b : Equations g a m B)
    (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    (hd : ∀ x y, f (x*y) = π x * f y + f x * π y) (hne : f ≠ 0)
    (hu : ∀ x y, u (x*y) = π x * u y + u x * π y) : ∃ c : L, u = c • f := by
  obtain ⟨X, ht⟩ := B.realizes f
  obtain ⟨Z, hz⟩ := B.realizes u
  have hx := b.critical p d h ht hd hne
  obtain ⟨c, hc⟩ := hx.multiple (motions p d h) (expected p d h) (b.tangent p d h hz hu)
  refine ⟨c, sub_eq_zero.mp ((hz.sub (ht.smul c)).detect ?_ (action_eq_zero.mpr hc))⟩
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hd, hu]
  ring

theorem Equations.no_extension (b : Equations g a m B) (p : Shape a n m)
    (w : Positive F a n m) (d : Divisorial K g)
    (hf : (solutions g a m).Finite) (hk : k ≤ 3) (h : Solution g a m H)
    (hd : ∀ x y, f (x*y) = π x * f y + f x * π y) (hne : f ≠ 0) :
    ¬∃ u : Dual L A, ∀ x y, u (x*y) = π x * u y + f x * f y + u x * π y := by
  rintro ⟨u, hu⟩
  obtain ⟨X, ht⟩ := B.realizes f
  obtain ⟨Z, hz⟩ := B.realizes u
  have hx := b.critical p d h ht hd hne
  apply (generic_ramification p w d hf hk h ⟨X,hx⟩).2.2 X Z hx
  intro i j
  have he : B.RankLE (steps g a m i j) (finrank L H - (j.val+1)) := by
    rw [h.1]
    exact b i j
  exact he.second (exact_ranks p d h i j) ht hz hd hu

end ThreePlane.Frame
