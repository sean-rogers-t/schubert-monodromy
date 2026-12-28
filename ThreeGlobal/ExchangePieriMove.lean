module

public import ThreeGlobal.ExchangePieriRows

/-!
# A common ambient motion for two solutions

For each flag the height-two part gives columns on which both
quotient maps vanish. In the next dᵢ + 1 columns both projections
must have rank at most one. Two marked columns give the lines in
the two projected planes. They may coincide outside the four
distinguished labels.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Double.Four

open ThreePlane.Frame ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (t : Four s) (W : ∀ b, t.Rows K b)

def move : Mat (R K ι n) n :=
  Matrix.of fun r c =>
    if r = t.axis false false then (W false).u c
    else if r = t.axis false true then (W false).v c
    else if r = t.axis true false then (W true).u c
    else (W true).v c

theorem move_low (b : Bool) (r : Fin n) :
    t.move W (t.axis b false) r = (W b).u r := by
  cases b <;> simp [move,axis]

theorem move_high (b : Bool) (r : Fin n) :
    t.move W (t.axis b true) r = (W b).v r := by
  cases b <;> simp [move,axis]

theorem move_zero : origin (t.move W) = 0 := by
  ext r c
  simp only [origin,Matrix.map_apply,move,Matrix.of_apply,Matrix.zero_apply]
  split_ifs
  · exact ((W false).zero c).1
  · exact ((W false).zero c).2
  · exact ((W true).zero c).1
  exact ((W true).zero c).2

variable (K : Type) [Field K]

def atom (i : ι) (b : Bool) : Fin n → R K ι n :=
  Pi.single (t.axis b true) 1 - Pi.single (t.axis b false) (C (slope K b i))

theorem atom_low (i : ι) (b : Bool) :
    t.atom K i b (t.axis b false) = -(C (slope K b i)) := by
  simp [atom,t.axis_ne]

theorem atom_high (i : ι) (b : Bool) :
    t.atom K i b (t.axis b true) = 1 := by
  simp [atom,(t.axis_ne b).symm]

theorem atom_other (i : ι) (b j : Bool) :
    t.atom K i (!b) (t.axis b j) = 0 := by
  simp [atom,t.axis_other]

open scoped Classical in
def base (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun r c =>
    if t.normal (i,c) then (Pi.single (t.lane (i,c)) 1 : Fin n → R K ι n) r
    else (if c = t.anchor false i then t.atom K i false r else 0) +
         (if c = t.anchor true i then t.atom K i true r else 0)

theorem base_axis (i : ι) (c : Fin n) (b j : Bool) :
    t.base K i (t.axis b j) c =
      if c = t.anchor b i then t.atom K i b (t.axis b j) else 0 := by
  rw [base,Matrix.of_apply]
  split
  next hn =>
    have ne : c ≠ t.anchor b i := fun e => t.anchor_not_normal b i (e ▸ hn)
    have low : t.axis b j ≠ t.lane (i,c) := by
      have := t.lane_ge hn
      have := t.axis_lt b j
      omega
    rw [ite_eq_right ne,Pi.single_eq_of_ne low]
  have z := t.atom_other K i b j
  cases b <;> simp only [Bool.not_false,Bool.not_true] at z <;> simp [z]

theorem base_low (i : ι) (c : Fin n) (b : Bool) :
    t.base K i (t.axis b false) c =
      if c = t.anchor b i then -(C (slope K b i)) else 0 := by
  rw [base_axis,atom_low]

theorem base_high (i : ι) (c : Fin n) (b : Bool) :
    t.base K i (t.axis b true) c = if c = t.anchor b i then 1 else 0 := by
  rw [base_axis,atom_high]

theorem base_jet (u : Coord ι n) (i : ι) : jet u (t.base K i) = 0 := by
  ext r c
  simp only [jet,Matrix.map_apply,base,Matrix.of_apply,atom,Pi.sub_apply,
    Pi.single_apply,Matrix.zero_apply]
  simp [apply_ite (pderiv u)]

variable {K : Type} [Field K] (W : ∀ b, t.Rows K b)

theorem move_normal (i : ι) (c r : Fin n) (h : t.normal (i,c)) :
    (t.move W * t.base K i) r c = t.move W r (t.lane (i,c)) := by
  change (t.move W r) ⬝ᵥ (t.base K i).col c = _
  have eq : (t.base K i).col c = Pi.single (t.lane (i,c)) 1 := by
    funext v
    rw [Matrix.col_apply,base,Matrix.of_apply,ite_eq_left h]
  rw [eq,dotProduct_single_one]

theorem move_cross (b : Bool) {i : ι} (hi : i ∈ t.labels) (r : Fin n) :
    (t.move W * t.base K i) r (t.anchor (!b) i) =
      t.move W r (t.axis (!b) true) - C (slope K (!b) i) * t.move W r (t.axis (!b) false) := by
  change (t.move W r) ⬝ᵥ (t.base K i).col (t.anchor (!b) i) = _
  have eq : (t.base K i).col (t.anchor (!b) i) = t.atom K i (!b) := by
    funext v
    rw [Matrix.col_apply,base,Matrix.of_apply,ite_eq_right (t.anchor_not_normal (!b) i)]
    have ne := t.anchor_other b hi
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ne ⊢ <;> simp [ne]
  rw [eq,atom,dotProduct_sub,dotProduct_single_one,dotProduct_single,mul_comm]

def rem (i : ι) : Mat (R K ι n) n :=
  input K i - t.move W * t.base K i

theorem rem_zero (i : ι) (r c : Fin n) : constantCoeff (t.rem W i r c) = 0 := by
  have h := congrArg (fun M : Mat K n => M r c)
    (show origin (t.move W * t.base K i) = 0 by rw [origin_mul,t.move_zero,Matrix.zero_mul])
  change constantCoeff ((t.move W * t.base K i) r c) = 0 at h
  simp [rem,h,input]

theorem rem_rect (i : ι) (c : Fin n) (b j : Bool) (h : c.val < a i 1) :
    t.rem W i (t.axis b j) c = 0 := by
  have d := (W b).full (i,c) h
  rw [rem,Matrix.sub_apply,move_normal _ _ _ _ _ (.inl h)]
  cases j
  · rw [move_low,d.1]
    exact sub_self _
  rw [move_high,d.2]
  exact sub_self _

theorem rem_equation (i : ι) (c : Fin n) (b : Bool)
    (le : c.val ≤ a i 0) (ne : c ≠ t.anchor b i) :
    t.rem W i (t.axis b false) c +
      C (slope K b i) * t.rem W i (t.axis b true) c = 0 := by
  have e : (t.move W * t.base K i) (t.axis b false) c +
      C (slope K b i) * (t.move W * t.base K i) (t.axis b true) c = t.value K b (i,c) := by
    rcases t.positions b le ne with (h|h)|⟨hi,he⟩
    · rw [t.move_normal W i c _ (.inl h),t.move_normal W i c _ (.inl h),move_low,move_high,
        ((W b).full (i,c) h).1,((W b).full (i,c) h).2]
      rfl
    · rw [t.move_normal W i c _ (.inr h),t.move_normal W i c _ (.inr h),move_low,move_high]
      exact (W b).part (i,c) h
    subst c
    rw [t.move_cross W b hi,t.move_cross W b hi,move_low,move_low,move_high,move_high]
    exact (W b).mix i hi
  unfold rem
  rw [Matrix.sub_apply,Matrix.sub_apply,mul_sub,sub_add_sub_comm,e]
  exact sub_self _

end ThreePlane.Compute.Pieri.Double.Four
