module

public import ThreeGlobal.ExchangeSolve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Extracting finite evidence for the result of an algebraic decision

All checks below consist of arithmetic on the encoded data. They do
not invoke the solver. The generator is separate from the verifier.
-/

@[expose] public section
namespace ThreePlane.Compute

def Search.extract {A : Type} [Encodable A] (f : A → Bool)
    (h : ∃ a, f a = true) : {a // f a = true} :=
  let hit := scan (accepts f) ((exists_accepts f).mpr h) 0 (Nat.zero_le _)
  match hd : Encodable.decode (α := A) hit.val with
  | none => False.elim (by
      have hh := hit.property
      simp [accepts,hd] at hh)
  | some a => ⟨a, by simpa [accepts,hd] using hit.property⟩

namespace Code

variable {T σ : Type} [DecidableEq T] [Encodable T] [Fintype σ] [DecidableEq σ]
    [Encodable σ] (p : List (Term T σ))

theorem yes_result : (∃ w, checkYes p w = true) ↔ solve p = true := by
  let E := AlgebraicClosure (Base T)
  have yes := yes_iff E p
  have no := no_iff E p
  rw [yes]
  simp only [solve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,Search.race_iff yes no]
  constructor
  · intro h
    exact Or.inr ⟨fun hn => no.mp ⟨_,hn⟩ h,h⟩
  rintro ((h₁ | h₀) | ⟨_,h⟩)
  · exact yes.mp ⟨_,h₁⟩
  · exact yes.mp ⟨_,h₀⟩
  exact h

theorem no_result : (∃ w, checkNo p w = true) ↔ solve p ≠ true := by
  rw [ne_eq, ← yes_result, yes_iff (AlgebraicClosure (Base T)), no_iff (AlgebraicClosure (Base T))]

def extractYes (h : solve p = true) : {w : Yes p // checkYes p w = true} :=
  if h₁ : checkYes p (trial p 1) = true then ⟨_,h₁⟩
  else if h₀ : checkYes p (trial p 0) = true then ⟨_,h₀⟩
  else Search.extract (checkYes p) ((yes_result p).mpr h)

def extractNo (h : solve p ≠ true) : {w : No p // checkNo p w = true} :=
  let t : No p := fun _ => Raw.con ((RF.ops T).num 1)
  if h₁ : checkNo p t = true then ⟨t,h₁⟩
  else Search.extract (checkNo p) ((no_result p).mpr h)

end Code
end ThreePlane.Compute
