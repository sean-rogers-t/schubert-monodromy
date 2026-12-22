module

public import Schubert.PenCount
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Exhaustion of the nearby fibers by two signed branches and companions

At the center the two signed branches coalesce. Off the center the local
injectivity hypothesis separates them. In either case the number of distinct
points supplied by the branches exhausts the available fiber cardinality.
-/

noncomputable section
namespace Schubert.PenCount
open Filter
open scoped Topology

variable {D I : Type*}

private theorem prepend {a : D} {w : I → D} (hw : Function.Injective w)
    (hd : ∀ i, a ≠ w i) : Function.Injective (fun o : Option I => o.elim a w) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (hd j h).elim
  · exact (hd i h.symm).elim
  · exact congrArg some (hw h)

private theorem full [Finite I] {P : D → Prop} [Finite {x // P x}]
    {a : D} {w : I → D} (ha : P a) (hw : ∀ i, P (w i))
    (hi : Function.Injective w) (hd : ∀ i, a ≠ w i)
    (hc : Nat.card {x // P x} ≤ Nat.card I + 1) (x : D) :
    P x ↔ x = a ∨ ∃ i, x = w i := by
  let f : Option I → {x // P x} := fun o => o.elim ⟨a, ha⟩ (fun i => ⟨w i, hw i⟩)
  have inj : Function.Injective f := by
    have hf (o : Option I) : (f o).val = o.elim a w := by cases o <;> rfl
    intro i j h
    exact prepend hi hd ((hf i).symm.trans ((congrArg Subtype.val h).trans (hf j)))
  have sur := (inj.bijective_of_nat_card_le (by rw [Finite.card_option]; exact hc)).2
  constructor
  · intro hx
    obtain ⟨_ | i, h⟩ := sur ⟨x, hx⟩
    · exact Or.inl (congrArg Subtype.val h.symm)
    · exact Or.inr ⟨i, congrArg Subtype.val h.symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ha
    · exact hw i

variable [TopologicalSpace D] [T2Space D] {d : ℕ}

private theorem persist [Finite I] (F : ℂ → I → D)
    (h : ∀ i, ContinuousAt (fun s => F s i) 0) (hi : Function.Injective (F 0)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), Function.Injective (F s) := by
  suffices ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i j, F s i = F s j → i = j from
    this.mono fun _ H _ _ => H _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ => he
  obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds
    (show F 0 i ≠ F 0 j from fun e => he (hi e))
  filter_upwards [(h i).tendsto hU, (h j).tendsto hV] with s hs ht
  intro eq
  exact (Set.disjoint_left.mp hd (show F s i ∈ U from hs)
    (show F s i ∈ V from eq.symm ▸ (show F s j ∈ V from ht))).elim

/-- The local square-root pair and the other branches give exactly the entire
fiber, including at the point where the pair comes together. -/
theorem exhaust (hd : 2 ≤ d) (R : ℂ → D → Prop) (b : ℂ)
    (h : ∀ t, Finite {x // R t x} ∧ Nat.card {x // R t x} ≤ d)
    (h0 : Nat.card {x // R b x} + 1 = d)
    (A : ℂ → D) (ha : ContinuousAt A 0)
    (inj : ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (s ^ 2, A s)) U)
    (ra : ∀ᶠ s in 𝓝 (0 : ℂ), R (b + s ^ 2) (A s))
    (W : Fin (d - 2) → ℂ → D) (cw : ∀ i, ContinuousAt (W i) b)
    (rw : ∀ i, ∀ᶠ t in 𝓝 b, R t (W i t))
    (iw : Function.Injective (fun i => W i b)) (dis : ∀ i, A 0 ≠ W i b) :
    ∀ᶠ s in 𝓝 (0 : ℂ), (s ≠ 0 → A s ≠ A (-s)) ∧
      Function.Injective (fun i => W i (b + s ^ 2)) ∧
      (∀ i, A s ≠ W i (b + s ^ 2)) ∧
      (∀ x : D, R (b + s ^ 2) x ↔ x = A s ∨ x = A (-s) ∨ ∃ i, x = W i (b + s ^ 2)) := by
  let t (s : ℂ) := b + s ^ 2
  have ht0 : t 0 = b := by simp [t]
  have ht : Tendsto t (𝓝 0) (𝓝 b) := by
    simpa only [ht0] using (show Continuous t from
      continuous_const.add (continuous_id.pow 2)).continuousAt (x := 0) |>.tendsto
  let F (s : ℂ) (o : Option (Fin (d - 2))) := o.elim (A s) (fun i => W i (t s))
  have F0 : Function.Injective (F 0) := by
    unfold F
    rw [ht0]
    exact prepend iw dis
  have cf (o) : ContinuousAt (fun s => F s o) 0 := by
    cases o with
    | none => exact ha
    | some i =>
      change Tendsto (fun s => W i (t s)) (𝓝 0) (𝓝 (W i (t 0)))
      rw [ht0]
      exact (cw i).tendsto.comp ht
  have hi := persist F cf F0
  have hr : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, R (t s) (W i (t s)) :=
    eventually_all.mpr fun i => ht.eventually (rw i)
  have neg : Tendsto (fun s : ℂ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
  obtain ⟨U, hu, hu'⟩ := inj
  filter_upwards [hu, neg hu, ra, neg.eventually ra, hi, neg.eventually hi, hr]
    with s hs hn hsA hnA hsI hnI hw
  have hpair (ne : s ≠ 0) : A s ≠ A (-s) := fun he =>
    ne (CharZero.eq_neg_self_iff.mp (hu' hs hn (Prod.ext (neg_sq s).symm he)))
  have hcomp : Function.Injective (fun i => W i (t s)) :=
    fun _ _ he => Option.some.inj (hsI (show F s (some _) = F s (some _) from he))
  have hdis (i) : A s ≠ W i (t s) :=
    fun he => (show (none : Option (Fin (d - 2))) ≠ some i from by simp)
      (hsI (show F s none = F s (some i) from he))
  refine ⟨hpair, hcomp, hdis, ?_⟩
  have fin : Finite {x // R (t s) x} := (h (t s)).1
  by_cases zero : s = 0
  · have count : Nat.card {x // R (t s) x} ≤ Nat.card (Fin (d - 2)) + 1 := by
      rw [zero, ht0, Nat.card_fin]
      omega
    intro x
    have H := full (P := R (t s)) hsA hw hcomp hdis count x
    simpa only [zero, neg_zero, or_self_left, t] using H
  have ts : t (-s) = t s := by simp [t]
  have hi' : Function.Injective (fun o : Option (Fin (d - 2)) =>
      o.elim (A (-s)) (fun i => W i (t s))) := by
    unfold F at hnI
    rwa [ts] at hnI
  let w := fun o : Option (Fin (d - 2)) => o.elim (A (-s)) (fun i => W i (t s))
  have hw' (o) : R (t s) (w o) := by
    cases o with
    | none => simpa only [neg_sq] using! hnA
    | some i => exact hw i
  have hdis' (o) : A s ≠ w o := by cases o with
    | none => exact hpair zero
    | some i => exact hdis i
  have count : Nat.card {x // R (t s) x} ≤ Nat.card (Option (Fin (d - 2))) + 1 := by
    rw [Finite.card_option, Nat.card_fin]
    exact (h (t s)).2.trans (by omega)
  intro x
  refine (full (P := R (t s)) hsA hw' hi' hdis' count x).trans (or_congr_right ?_)
  constructor
  · rintro ⟨_ | i, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨i, hx⟩
  · rintro (hx | ⟨i, hx⟩)
    · exact ⟨none, hx⟩
    · exact ⟨some i, hx⟩

end Schubert.PenCount

