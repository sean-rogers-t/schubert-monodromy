module

public import ThreeGlobal.ExchangeRecoverTower
public import ThreeGlobal.ExchangeWreathInduced

/-!
# Intrinsic recursion on the actual permutation action

The reading relation below does not mention subset coordinates or
wreath presentations. At each step it uses invariant partitions and
single-class support, ordered-pair counts, class sizes and the induced
action on the quotient.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Ω Q I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y} {R : Setoid Ω}

theorem onClasses_exists (h : Invariant π R) :
    ∃ a : G →* Perm (Quotient R),
      ∀ g x, Quotient.mk R (π g x) = a g (Quotient.mk R x) :=
  induced_action Quotient.mk_surjective (fun g x y hxy =>
    Quotient.sound ((h g x y).mpr (Quotient.exact hxy)))

def onClasses (h : Invariant π R) : G →* Perm (Quotient R) :=
  (onClasses_exists h).choose

theorem onClasses_apply (h : Invariant π R) (g : G) (x : Ω) :
    onClasses h g (Quotient.mk R x) = Quotient.mk R (π g x) :=
  ((onClasses_exists h).choose_spec g x).symm

theorem Projects.quotient [Nonempty Y] (pr : Projects π q (fun x => (e x).1))
    (inv : Invariant π (fibers e)) :
    ∃ f, SameAction (onClasses inv) q f := by
  let p : Quotient (fibers e) → I :=
    Quotient.lift (fun x => (e x).1) (fun _ _ h => fibers_iff.mp h)
  have bij : Function.Bijective p := by
    constructor
    · intro a b
      exact Quotient.inductionOn₂ a b fun _ _ eq => Quotient.sound (fibers_iff.mpr eq)
    intro i
    obtain ⟨x,hx⟩ := first_surjective e i
    exact ⟨Quotient.mk _ x,hx⟩
  let f := Equiv.ofBijective p bij
  have step (g δ) (h : ∀ x, (e (π g x)).1 = q δ (e x).1) :
      ∀ u, f (onClasses inv g u) = q δ (f u) := by
    intro u
    induction u using Quotient.inductionOn with
    | _ x =>
      rw [onClasses_apply]
      exact h x
  refine ⟨f,fun g => ?_,fun δ => ?_⟩
  · obtain ⟨δ,h⟩ := pr.forward g
    exact ⟨δ,step _ _ h⟩
  obtain ⟨g,h⟩ := pr.backward δ
  exact ⟨g,step _ _ h⟩

/-- An intrinsic reading. For arbitrary groups success of this reading
alone need not imply fullness. Correctness is proved on the full class. -/
inductive Reads : {G Ω : Type} → [Group G] → (G →* Perm Ω) → List (ℕ × ℕ) → Prop
  | point {G Ω : Type} [Group G] {π : G →* Perm Ω} (one : ∃ P : Ω, ∀ X, X = P) :
      Reads π []
  | step {G Ω : Type} [Group G] {π : G →* Perm Ω} {R : Setoid Ω}
      {xs : List (ℕ × ℕ)} {N j : ℕ}
      (bot : Bottom π R) (lo : 1 ≤ j) (hi : 2*j ≤ N)
      (hr : pairRank π R = j+1) (hd : ∀ x, classSize R x = N.choose j)
      (rest : Reads (onClasses bot.invariant) xs) :
      Reads π ((N,j) :: xs)

variable {xs ys : List (ℕ × ℕ)}

theorem Reads.nil_of_point (h : Reads π xs) (one : ∃ x : Ω, ∀ y, y = x) : xs = [] := by
  cases h with
  | point => rfl
  | step bot =>
    obtain ⟨_,x,m,_⟩ := bot.supported
    obtain ⟨_,o⟩ := one
    exact (m ((o _).trans (o x).symm)).elim

theorem Reads.unique (a : Reads π xs) (b : Reads π ys) : xs = ys := by
  induction a generalizing ys with
  | point one => exact (b.nil_of_point one).symm
  | @step Ω _ π R xs N j bot lo hi hr hd rest ih =>
    cases b with
    | point one => exact (Reads.step bot lo hi hr hd rest).nil_of_point one
    | @step _ _ _ S ys M k other _ _ hr' hd' tail =>
      obtain rfl := bot.unique other
      obtain ⟨_,x,_⟩ := bot.supported
      obtain ⟨ej,en⟩ := subset_parameters_unique lo (by omega : j ≤ N)
        hr (hd x) hr' (hd' x)
      exact congr (congrArg List.cons (Prod.ext en ej)) (ih tail)

theorem Tower.reads (t : Tower π xs) : Reads π xs := by
  induction xs generalizing G Ω with
  | nil =>
    cases t with
    | point one => exact .point one
  | cons k xs ih =>
    cases t with
    | layer prev lo hi stage =>
      have := prev.full.nonempty
      have := subset_nontrivial lo hi
      have bot := stage.bottom prev.full.transitive lo hi
      obtain ⟨f,h⟩ := stage.transport.projects.quotient bot.invariant
      exact .step bot lo hi (stage.pairRank_fibers prev.full.transitive hi)
        (classSize_fibers _) (ih (prev.transfer h.symm))

theorem Full.tower_iff_reads (h : Full π) : Tower π xs ↔ Reads π xs := by
  refine ⟨Tower.reads,fun r => ?_⟩
  obtain ⟨_,t⟩ := h.tower
  exact t.reads.unique r ▸ t

theorem Full.unique_reading (h : Full π) : ∃! xs, Reads π xs := by
  obtain ⟨xs,t⟩ := h.tower
  exact ⟨xs,t.reads,fun _ r => r.unique t.reads⟩

end ThreePlane.Exchange.Wreath
