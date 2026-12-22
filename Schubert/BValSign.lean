module

public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-! # Parity of a closed sequence of genuine jumps on two letters -/

noncomputable section
namespace Schubert.BVal
open Equiv Equiv.Perm

variable {I : Type*} {σ τ : Perm I}

private theorem agree_off_one {u : I} (agree : ∀ x, x ≠ u → σ x = τ x) : σ = τ := by
  apply Equiv.ext
  intro x
  by_cases e : x = u
  · subst x
    obtain ⟨y,hy⟩ := τ.surjective (σ u)
    by_cases ne : y = u
    · exact hy.symm.trans (congrArg τ ne)
    · exact (ne (σ.injective ((agree y ne).trans hy))).elim
  exact agree x e

private theorem swap_image {u v : I} (ne : σ ≠ τ)
    (outside : ∀ x, x ≠ u → x ≠ v → σ x = τ x) : σ u = τ v := by
  obtain ⟨y,hy⟩ := τ.surjective (σ u)
  by_cases hv : y = v
  · exact hy.symm.trans (congrArg τ hv)
  by_cases hu : y = u
  · subst y
    apply (ne (agree_off_one (u:=v) ?_)).elim
    intro x xv
    by_cases xu : x = u
    · subst x
      exact hy.symm
    · exact outside x xu xv
  · exact (hu (σ.injective ((outside y hu hv).trans hy))).elim

theorem genuine_swap [DecidableEq I] (ne : σ ≠ τ)
    (small : ∃ u v : I, ∀ x, x ≠ u → x ≠ v → σ x = τ x) :
    ∃ u v, u ≠ v ∧ σ = τ * swap u v := by
  obtain ⟨u,v,h⟩ := small
  have uv : u ≠ v := by
    rintro rfl
    exact ne (agree_off_one (u:=u) (fun x hx => h x hx hx))
  refine ⟨u,v,uv,Equiv.ext fun x => ?_⟩
  rw [Perm.mul_apply]
  by_cases xu : x = u
  · rw [xu,swap_apply_left]
    exact swap_image ne h
  by_cases xv : x = v
  · rw [xv,swap_apply_right]
    exact swap_image ne (fun i iv iu => h i iu iv)
  rw [swap_apply_of_ne_of_ne xu xv]
  exact h x xu xv

theorem even_jumps [Fintype I] {n : ℕ} (m : Fin (n+1) → Perm I)
    (cycle : m (Fin.last n) = m 0) (ne : ∀ j : Fin n, m j.succ ≠ m j.castSucc)
    (small : ∀ j : Fin n, ∃ u v, ∀ i, i ≠ u → i ≠ v → m j.succ i = m j.castSucc i) : Even n := by
  classical
  have sign_step (j : Fin n) : sign (m j.succ) = sign (m j.castSucc) * (-1) := by
    obtain ⟨u,v,uv,e⟩ := genuine_swap (ne j) (small j)
    rw [e,sign_mul,sign_swap uv]
  have step (j : Fin (n+1)) : sign (m j) = sign (m 0) * (-1) ^ j.val := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => rw [sign_step,ih,Fin.val_castSucc,Fin.val_succ,pow_succ,mul_assoc]
  have e := step (Fin.last n)
  rw [cycle,Fin.val_last] at e
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℤˣ) ≠ 1 by decide)).mp
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

end Schubert.BVal

