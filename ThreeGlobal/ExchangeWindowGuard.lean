module

public import ThreeGlobal.ExchangeWindowParse

/-! Arity audit of the decision procedure. All calls to the apart
predicate can be guarded at the permitted window, even for synthetic
test functions which do not come from any geometry. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {test alt : Probe} {L : ℕ}

def restrict (L : ℕ) (test : Probe) : Probe :=
  fun i r t => if t+2 ≤ L then test i r t else false

theorem letters_congr (h : ∀ i r t, t+2 ≤ L → test i r t = alt i r t)
    (j : ℕ) (bs : List ℕ) : letters test L j bs = letters alt L j bs := by
  have eq : fits test L j bs = fits alt L j bs := by
    funext u
    simp only [fits]
    split
    next small =>
      split
      · rfl
      next big =>
        have pos : 1 ≤ j := by
          cases j with
          | zero => simp at small; omega
          | succ j => omega
        exact h _ _ _ (division pos (lt_of_not_ge big) small).2.1
    rfl
  rw [letters,letters,eq]

theorem recover_congr (h : ∀ i r t, t+2 ≤ L → test i r t = alt i r t)
    (cut : ℕ → Bool) (bs : List ℕ) : recover cut test L bs = recover cut alt L bs := by
  suffices ∀ fuel l, parse cut test L fuel l = parse cut alt L fuel l from this _ _
  intro fuel
  induction fuel with
  | zero => intro l; rfl
  | succ fuel ih =>
    rintro (_|⟨b,l⟩)
    · rfl
    simp only [parse,letters_congr h,ih]

theorem restricted (L : ℕ) (cut : ℕ → Bool) (test : Probe) (bs : List ℕ) :
    recover cut (restrict L test) L bs = recover cut test L bs :=
  recover_congr (fun _ _ _ h => ite_eq_left h) cut bs

end ThreePlane.Exchange.Wreath.Local
