module

public import ThreeGlobal.ExchangePieriMove

/-!
# Integrating the two first-order solutions

A quadratic correction realizes the varying lines exactly.
The correction has zero first jet, so the final flag entries
remain algebraically independent.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double.Four

open ThreePlane.Frame ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (t : Four s) (W : ∀ b, t.Rows K b)

def error (i : ι) (b : Bool) :=
  t.rem W i (t.axis b false) (t.anchor b i) +
    C (slope K b i) * t.rem W i (t.axis b true) (t.anchor b i)

def change (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun r c =>
    if r = t.axis false false then t.error W i false * t.rem W i (t.axis false true) c
    else if r = t.axis true false then t.error W i true * t.rem W i (t.axis true true) c
    else 0

theorem change_low (i : ι) (c : Fin n) (b : Bool) :
    t.change W i (t.axis b false) c = t.error W i b * t.rem W i (t.axis b true) c := by
  cases b <;> simp [change,axis]

theorem change_high (i : ι) (c : Fin n) (b : Bool) : t.change W i (t.axis b true) c = 0 := by
  cases b <;> simp [change,axis]

theorem error_zero (i : ι) (b : Bool) : constantCoeff (t.error W i b) = 0 := by
  simp [error,t.rem_zero W]

theorem change_zero (i : ι) : origin (t.change W i) = 0 := by
  ext r c
  simp only [origin,Matrix.map_apply,change,Matrix.of_apply,Matrix.zero_apply]
  split_ifs <;> simp [t.error_zero W]

theorem change_jet (u : Coord ι n) (i : ι) : jet u (t.change W i) = 0 := by
  ext r c
  simp only [jet,Matrix.map_apply,change,Matrix.of_apply,Matrix.zero_apply]
  split_ifs <;> simp [Derivation.leibniz,smul_eq_mul,t.error_zero W,t.rem_zero W]

def core (i : ι) := t.base K i + t.rem W i + t.change W i
def frames (i : ι) := (1 + t.move W) * t.core W i

theorem core_rect (i : ι) (c : Fin n) (b j : Bool) (h : c.val < a i 1) :
    t.core W i (t.axis b j) c = 0 := by
  have ne : c ≠ t.anchor b i := by have := t.anchor_bounds b i; omega
  rw [core,Matrix.add_apply,Matrix.add_apply,base_axis,ite_eq_right ne,rem_rect _ _ i c b j h]
  cases j
  · rw [change_low,rem_rect _ _ i c b true h,mul_zero,zero_add,zero_add]
  rw [change_high,zero_add,zero_add]

theorem core_line (i : ι) (c : Fin n) (b : Bool) (h : c.val ≤ a i 0) :
    t.core W i (t.axis b false) c +
      (C (slope K b i) - t.error W i b) * t.core W i (t.axis b true) c = 0 := by
  rw [core,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
    base_low,base_high,change_low,change_high,add_zero]
  by_cases e : c = t.anchor b i
  · subst c
    rw [ite_eq_left rfl,ite_eq_left rfl,error]
    ring
  rw [ite_eq_right e,ite_eq_right e,zero_add,zero_add,sub_mul,
    add_assoc,add_sub_cancel,t.rem_equation W i c b h e]

theorem frames_jet (u : Coord ι n) (i : ι) :
    jet u (t.frames W i) = jet u (input K i) := by
  have eq : t.move W * t.base K i + t.rem W i = input K i := by
    rw [rem,add_sub_cancel]
  rw [← eq]
  have hz : origin (t.rem W i) = 0 := by ext r c; exact t.rem_zero W i r c
  simp only [frames,core,jet_mul,jet_add,jet_one,t.base_jet,t.change_jet,origin_add,
    origin_one,t.move_zero,t.change_zero,hz,add_zero,zero_add,Matrix.one_mul,Matrix.zero_mul]

theorem independent [CharZero K] :
    AlgebraicIndependent K (outputs (t.frames W)) :=
  independent_of_jet (t.frames_jet W)

end ThreePlane.Compute.Pieri.Double.Four
