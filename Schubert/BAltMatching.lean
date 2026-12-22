module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A closed chain of matchings on two finite sets

A transition can change at most two pairs. Differences of the two upper
labels, and changes in the lower label matched to the first of them,
give two linear maps into the space of transition labels. Their pairing
telescopes to zero. Connectedness forces both kernels to consist only of
constants, giving the sharp lower bound on the number of transitions.
-/

noncomputable section
namespace Schubert.BAlt
open Module LinearMap Finset
open scoped Classical ComplexOrder

variable {U L : Type} {n : ℕ}

private def jumps (u v : Fin n → U) : (U → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun a j := a (u j) - a (v j)
  map_add' := by intro a b; funext j; simp; ring
  map_smul' := by intro s a; funext j; simp [mul_sub]

private theorem jump_rank [Fintype U] {u v : Fin n → U}
    (const : ∀ a : U → ℂ, (∀ j, a (u j) = a (v j)) → ∀ x y, a x = a y) :
    Fintype.card U ≤ finrank ℂ (range (jumps u v)) + 1 := by
  let A := jumps u v
  have hker : finrank ℂ (ker A) ≤ 1 := by
    rcases isEmpty_or_nonempty U with empty | hn
    · have b := Submodule.finrank_le (ker A)
      simpa [finrank_pi] using le_trans b (show finrank ℂ (U → ℂ) ≤ 1 by simp)
    obtain ⟨x⟩ := hn
    let eval : ker A →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (ker A).subtype
    have hi : Function.Injective eval := by
      apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      apply Subtype.ext
      funext y
      have eq := const a.val (fun j => sub_eq_zero.mp
        (congrFun (show A a.val = 0 from a.property) j)) y x
      exact eq.trans ha
    simpa using finrank_le_finrank_of_injective hi
  have eq := A.finrank_range_add_finrank_ker
  rw [finrank_pi] at eq
  change Fintype.card U ≤ finrank ℂ (range A) + 1
  omega

private theorem left_step (r s : U ≃ L) (u v : U)
    (same : ∀ i, i ≠ u → i ≠ v → s i = r i)
    (a : U → ℂ) (b : L → ℂ) (eq : a u = a v) (hr : ∀ i, a i = b (r i)) :
    ∀ i, a i = b (s i) := by
  intro i
  by_cases h : s i = r i
  · rw [h,hr]
  have hu (j) (ne : s j ≠ r j) : a j = a u := by
    by_cases h₁ : j = u
    · rw [h₁]
    by_cases h₂ : j = v
    · rw [h₂,eq]
    exact (ne (same j h₁ h₂)).elim
  obtain ⟨j,hj⟩ := r.surjective (s i)
  have changed : s j ≠ r j := by
    intro e
    have he := s.injective (e.trans hj)
    subst j
    exact h e
  rw [hu i h,← hu j changed,hr,hj]

variable [Fintype U] [Fintype L]

private theorem right_step (r s : U ≃ L) (u v : U)
    (same : ∀ i, i ≠ u → i ≠ v → s i = r i)
    (b : L → ℂ) (eq : b (s u) = b (r u)) :
    ∀ i, b (s i) = b (r i) := by
  have off (i) (h : i ≠ v) : b (s i) = b (r i) := by
    by_cases hi : i = u
    · rwa [hi]
    rw [same i hi h]
  intro i
  by_cases h : i = v
  · subst i
    have z : ∑ j, (b (s j) - b (r j)) = 0 := by
      rw [sum_sub_distrib,Equiv.sum_comp s,Equiv.sum_comp r,sub_self]
    rw [Fintype.sum_eq_single v (fun j hj => sub_eq_zero.mpr (off j hj))] at z
    exact sub_eq_zero.mp z
  exact off i h

private theorem pair_step (r s : U ≃ L) (u v : U)
    (same : ∀ i, i ≠ u → i ≠ v → s i = r i) (a : U → ℂ) (b : L → ℂ) :
    (a u - a v) * (b (s u) - b (r u)) =
      (∑ i, a i * b (s i)) - ∑ i, a i * b (r i) := by
  have e : ∑ i, (a i - a v) * (b (s i) - b (r i)) =
      (a u - a v) * (b (s u) - b (r u)) := by
    refine Fintype.sum_eq_single u (fun i hi => ?_)
    by_cases h : i = v
    · simp [h]
    simp [same i hi h]
  rw [← e]
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,Equiv.sum_comp s,Equiv.sum_comp r]
  ring

theorem matching_bound (m : Fin (n+1) → U ≃ L) (cycle : m (Fin.last n) = m 0)
    (small : ∀ j : Fin n, ∃ u v : U, ∀ i, i ≠ u → i ≠ v → m j.succ i = m j.castSucc i)
    (connected : ∀ (a : U → ℂ) (b : L → ℂ), (∀ j i, a i = b (m j i)) → ∀ x y, a x = a y) :
    Fintype.card U + Fintype.card L ≤ n + 2 := by
  choose u v same using small
  let w (j : Fin n) := m j.succ (u j)
  let z (j : Fin n) := m j.castSucc (u j)
  let A := jumps u v
  let B := jumps w z
  have left : Fintype.card U ≤ finrank ℂ (range A) + 1 := by
    apply jump_rank
    intro a ha
    apply connected a (a ∘ (m 0).symm)
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => exact left_step _ _ _ _ (same j) _ _ (ha j) ih
  have right : Fintype.card L ≤ finrank ℂ (range B) + 1 := by
    apply jump_rank
    intro b hb
    have h : ∀ x y, b (m 0 x) = b (m 0 y) := by
      apply connected (b ∘ m 0) b
      intro j
      induction j using Fin.induction with
      | zero => intro i; rfl
      | succ j ih =>
        exact fun i => (ih i).trans (right_step _ _ _ _ (same j) b (hb j) i).symm
    intro x y
    obtain ⟨p,rfl⟩ := (m 0).surjective x
    obtain ⟨q,rfl⟩ := (m 0).surjective y
    exact h p q
  have orth (a : U → ℂ) (b : L → ℂ) : A a ⬝ᵥ B b = 0 := by
    let f (j : Fin (n+1)) := ∑ i, a i * b (m j i)
    calc
      _ = ∑ j : Fin n, (f j.succ - f j.castSucc) :=
        Finset.sum_congr rfl fun j _ => pair_step _ _ _ _ (same j) a b
      _ = 0 := by
        have e := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
        have endpt : f (Fin.last n) = f 0 := by unfold f; rw [cycle]
        rw [endpt,add_comm] at e
        rw [sum_sub_distrib,add_right_cancel e,sub_self]
  have bot : range A ⊓ range B = ⊥ := by
    apply eq_bot_iff.mpr
    rintro t ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have star_eq : B (star b) = star (B b) := by funext j; simp [B,jumps]
    have h := orth a (star b)
    rw [star_eq,ha,hb] at h
    exact dotProduct_self_star_eq_zero.mp h
  have eq := (range A).finrank_sup_add_finrank_inf_eq (range B)
  rw [bot,finrank_bot] at eq
  have bound := Submodule.finrank_le (range A ⊔ range B : Submodule ℂ (Fin n → ℂ))
  rw [finrank_pi,Fintype.card_fin] at bound
  omega

end Schubert.BAlt
