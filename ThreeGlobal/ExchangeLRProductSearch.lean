module

public import ThreeGlobal.ExchangeLRProductReport

/-!
# Exact arithmetic inference from two numbers

For positive degree, `search d r` is exact for the normalized towers
of degree `d` with `r` off-diagonal orbitals. At one orbital the answer
is immediate. In the other branches the rank decreases by at least one.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Exchange.Wreath

variable {d r : ℕ} {xs : Levels}

theorem fits_zero : Fits d 0 xs ↔ d = 1 ∧ xs = [] := by
  cases xs with
  | nil => simp [fits_nil]
  | cons x xs =>
    rw [fits_step]
    simp only [Eligible,List.cons_ne_nil,and_false,iff_false]
    rintro ⟨⟨lo,_,le,_⟩,_⟩
    omega

theorem fits_one : Fits d 1 xs ↔ 2 ≤ d ∧ xs = [(d,1)] := by
  constructor
  · cases xs with
    | nil => simp [fits_nil]
    | cons x xs =>
      rintro ⟨good,hd,hb⟩
      obtain ⟨lo,hi⟩ := good x List.mem_cons_self
      have ex : x.2 + offDiagonal xs = 1 := hb
      have e : x.2 = 1 := by omega
      have hf : Fits (towerDegree xs) 0 xs :=
        ⟨fun y h => good y (List.mem_cons_of_mem _ h),rfl,by omega⟩
      obtain ⟨_,rfl⟩ := fits_zero.mp hf
      have hx : x.1 = d := by simpa [towerDegree,e] using hd
      exact ⟨by omega,by rw [show x = (d,1) from Prod.ext hx e]⟩
  rintro ⟨lo,rfl⟩
  simp [Fits,towerDegree,offDiagonal,Valid,lo]

def search (d r : ℕ) : Report :=
  if r = 0 then
    if d = 1 then .one [] else .zero
  else if r = 1 then
    if 2 ≤ d then .one [(d,1)] else .zero
  else
    Report.collect (fun x =>
      if 0 < x.2 then
        Report.prepend x (search (d / x.1.choose x.2) (r - x.2))
      else .zero) (options d r)
termination_by r
decreasing_by omega

theorem search_exact (hd : 0 < d) (r : ℕ) : (search d r).Models (Fits d r) := by
  induction r using Nat.strong_induction_on generalizing d with
  | ind r ih =>
    rw [search]
    split
    next e =>
      subst r
      split
      next h => exact fun xs => by simp [fits_zero,h]
      next h => exact fun xs => by simp [fits_zero,h]
    next nr =>
      split
      next e =>
        subst r
        split
        next h => exact fun xs => by simp [fits_one,h]
        next h => exact fun xs => by simp [fits_one,h]
      let P := fun (x : ℕ × ℕ) (l : Levels) =>
        ∃ u, Fits (d / x.1.choose x.2) (r - x.2) u ∧ l = x :: u
      refine Report.Models.congr (Report.collect_models (p := P) ?_) ?_
      · intro x hx
        obtain ⟨lo,hi,_,dvd⟩ := (mem_options hd _).mp hx
        rw [ite_eq_left (show 0 < x.2 by omega)]
        have pos := Nat.choose_pos (show x.2 ≤ x.1 by omega)
        exact (ih _ (by omega) (Nat.div_pos (Nat.le_of_dvd hd dvd) pos)).prepend x
      · intro l
        constructor
        · rintro ⟨x,hx,u,hu,rfl⟩
          exact (fits_step x u).mpr ⟨(mem_options hd _).mp hx,hu⟩
        intro h
        cases l with
        | nil => exact (nr (fits_nil.mp h).2).elim
        | cons x xs =>
          have e := (fits_step x xs).mp h
          exact ⟨x,(mem_options hd _).mpr e.1,xs,e.2,rfl⟩

theorem search_one_iff (hd : 0 < d) :
    search d r = .one xs ↔ ∀ ys, Fits d r ys ↔ ys = xs :=
  (search_exact hd r).one_iff _

end ThreePlane.Compute.LR.Certificate
