module

public import ThreeGlobal.ExchangeWreathBase

/-!
# Generating the full product from one supported transposition

The proof works for the natural action on letters and for their action on
subsets. With a preserved partition, a transposition supported on one
class generates the corresponding diagonal copy on every class.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I}

section Swaps

variable [DecidableEq Λ]

/-- A permutation carrying one ordered pair of distinct letters to another. -/
private theorem move_two {u v a b : Λ} (uv : u ≠ v) (ab : a ≠ b) :
    ∃ p : Perm Λ, p u = a ∧ p v = b := by
  let s := swap u a
  have su : s u = a := swap_apply_left _ _
  have ne : a ≠ s v := fun h => uv (s.injective (su.trans h))
  exact ⟨swap (s v) b * s,by rw [Perm.mul_apply,su,swap_apply_of_ne_of_ne ne ab],
    swap_apply_left _ _⟩

/-- A single class with a swap yields a swap on each class. -/
theorem Transport.swap_each (tr : Transport π q α e B) (inv : Invariant q B)
    (trans : ∀ i j, ∃ δ, q δ i = j)
    (seed : ∃ i u v g, u ≠ v ∧ OnClass π α e B g i (swap u v)) (j : I) :
    ∃ u v g, u ≠ v ∧ OnClass π α e B g j (swap u v) := by
  obtain ⟨i,u,v,g,uv,hg⟩ := seed
  obtain ⟨δ,rfl⟩ := trans i j
  obtain ⟨h,σ,hc,hh⟩ := tr.covers δ
  have t := hg.conjugate inv hc hh
  rw [mul_swap_eq_swap_mul,mul_inv_cancel_right] at t
  exact ⟨_,_,_,(σ i).injective.ne uv,t⟩

/-- Conjugate by the fiber stabilizer, then use induction by swaps. -/
theorem Transport.each_class [Nonempty Y] [Finite Λ] (tr : Transport π q α e B)
    (inv : Invariant q B) (trans : ∀ i j, ∃ δ, q δ i = j)
    (stab : ∀ i p, ∃ g, At π α e g i i p)
    (seed : ∃ i u v g, u ≠ v ∧ OnClass π α e B g i (swap u v))
    (j : I) (p : Perm Λ) : ∃ g, OnClass π α e B g j p := by
  obtain ⟨u,v,g,uv,hg⟩ := tr.swap_each inv trans seed j
  induction p using Perm.swap_induction_on with
  | one => exact ⟨1,OnClass.one⟩
  | swap_mul p a b ab ih =>
    obtain ⟨h,hh⟩ := ih
    obtain ⟨s,hs,ht⟩ := move_two uv ab
    obtain ⟨k,hk⟩ := stab j s
    have hc := hg.conjugate_inside inv tr hk
    rw [mul_swap_eq_swap_mul,mul_inv_cancel_right,hs,ht] at hc
    exact ⟨_,hc.mul hh⟩

end Swaps

/-- Peel off one entire class of a finitely supported family. The induction
is on indices, so it needs neither representatives nor a quotient ordering. -/
private theorem realize_supported (localAction : ∀ i p, ∃ g, OnClass π α e B g i p)
    (s : Finset I) (σ : I → Perm Λ) (hc : Constant B σ) (hs : ∀ i ∉ s, σ i = 1) :
    ∃ g, ∀ i, At π α e g i i (σ i) := by
  classical
  induction s using Finset.induction_on generalizing σ with
  | empty =>
    exact ⟨1,fun i => by rw [hs i (Finset.notMem_empty _)]; exact At.one⟩
  | @insert j s _ ih =>
    let τ (i : I) := if B.r j i then (1 : Perm Λ) else σ i
    have ct : Constant B τ := by
      intro i k h
      have eq : B.r j i ↔ B.r j k :=
        ⟨fun e => B.trans e h,fun e => B.trans e (B.symm h)⟩
      simp only [τ,eq,hc i k h]
    have st (i : I) (hi : i ∉ s) : τ i = 1 := by
      by_cases h : B.r j i
      · exact ite_eq_left h
      have ne : i ≠ j := fun e => h (e ▸ B.refl _)
      exact (ite_eq_right h).trans (hs i (by simp [hi,ne]))
    obtain ⟨g,hg⟩ := ih τ ct st
    obtain ⟨h,hh⟩ := localAction j (σ j)
    refine ⟨h*g,fun i => ?_⟩
    by_cases hij : B.r j i
    · simpa only [τ,ite_eq_left hij,mul_one,hc j i hij] using (hh.1 i hij).mul (hg i)
    simpa only [τ,ite_eq_right hij,one_mul] using (hh.2 i hij).mul (hg i)

/-- Correct an arbitrary lift on its source fibers to realize any prescribed
family of label permutations. -/
theorem Transport.exact_of_local [Finite I] (tr : Transport π q α e B)
    (localAction : ∀ i p, ∃ g, OnClass π α e B g i p) : Exact π q α e B := by
  let := Fintype.ofFinite I
  refine ⟨tr.forward,fun δ σ hc => ?_⟩
  obtain ⟨g,θ,ht,hg⟩ := tr.covers δ
  let τ (i : I) := (θ i)⁻¹ * σ i
  have ct : Constant B τ := fun i j h => by simp only [τ,ht i j h,hc i j h]
  obtain ⟨h,hh⟩ := realize_supported localAction Finset.univ τ ct
    (fun i hi => (hi (Finset.mem_univ _)).elim)
  exact ⟨g*h,fun i => by simpa only [τ,mul_inv_cancel_left] using (hg i).mul (hh i)⟩

variable [Finite I] [Finite Λ] [DecidableEq Λ] [Nonempty Y]

/-- Once the common letter matching and its invariance have been
established, one supported swap suffices for the synchronized conclusion. -/
theorem exact_of_class_swap (tr : Transport π q α e B)
    (inv : Invariant q B) (trans : ∀ i j, ∃ δ, q δ i = j)
    (stab : ∀ i p, ∃ g, At π α e g i i p)
    (seed : ∃ i u v g, u ≠ v ∧ OnClass π α e B g i (swap u v)) :
    Exact π q α e B :=
  tr.exact_of_local (tr.each_class inv trans stab seed)

/-- Exact full imprimitive wreath action from a transposition supported
on just one fiber. The letter action may itself be a subset action. -/
theorem exact_of_swap (tr : Transport π q α e ⊥)
    (trans : ∀ i j, ∃ δ, q δ i = j)
    (stab : ∀ i p, ∃ g, At π α e g i i p)
    (seed : ∃ i u v g, u ≠ v ∧ At π α e g i i (swap u v) ∧
      ∀ j, j ≠ i → At π α e g j j 1) :
    Exact π q α e ⊥ := by
  obtain ⟨i,u,v,g,uv,hg,off⟩ := seed
  refine exact_of_class_swap tr (invariant_bot q) trans stab ⟨i,u,v,g,uv,?_,?_⟩
  · intro j h
    change i = j at h
    exact h ▸ hg
  exact fun j h => off j (fun e => h e.symm)

end ThreePlane.Exchange.Wreath
