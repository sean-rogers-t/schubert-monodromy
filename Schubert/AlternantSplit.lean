module

public import Schubert.AlternantTrail

@[expose] public section

/-! # Recursive decomposition of all horizontal-strip trails -/

noncomputable section
namespace Schubert.Alternant.Trail

variable {k s : ℕ} {x y : Fin k → ℕ} {b : Fin (s+1) → ℕ}

theorem head_prepend (d : Strip x (b 0))
    (Q : Trail (x + d.val.val) y (fun i : Fin s => b i.succ)) :
    (prepend d Q).head = d := by
  apply Subtype.ext
  apply Subtype.ext
  change (prepend d Q).width (Fin.succ 0) - x = d.val.val
  simp only [prepend,Fin.cons_succ,Q.start]
  funext j
  simp

theorem hext {x' : Fin k → ℕ} {a : Fin s → ℕ} {P : Trail x y a} {Q : Trail x' y a}
    (e : x = x') (h : P.width = Q.width) : HEq P Q := by
  subst x'
  exact heq_of_eq (Trail.ext h)

/-- Cut off the first horizontal strip.  The dependent second component
starts at precisely the endpoint of that strip. -/
def splitEquiv :
    Trail x y b ≃ Σ d : Strip x (b 0), Trail (x + d.val.val) y (fun i : Fin s => b i.succ) where
  toFun P := ⟨P.head,P.tail⟩
  invFun Q := prepend Q.1 Q.2
  left_inv P := by
    apply Trail.ext
    funext i
    cases i using Fin.cases with
    | zero => exact P.start.symm
    | succ i => simp only [prepend,tail,Fin.cons_succ]
  right_inv := by
    rintro ⟨d,Q⟩
    apply Sigma.ext (head_prepend d Q)
    refine hext (congrArg (fun e : Strip x (b 0) => x + e.val.val) (head_prepend d Q)) ?_
    funext i
    simp only [prepend,tail,Fin.cons_succ]

theorem card_succ (x y : Fin k → ℕ) (b : Fin (s+1) → ℕ) :
    Nat.card (Trail x y b) = ∑ d : Strip x (b 0),
      Nat.card (Trail (x + d.val.val) y (fun i : Fin s => b i.succ)) := by
  rw [Nat.card_congr splitEquiv,Nat.card_sigma]

end Schubert.Alternant.Trail
