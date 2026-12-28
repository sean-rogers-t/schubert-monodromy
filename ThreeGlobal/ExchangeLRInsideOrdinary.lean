module

public import ThreeGlobal.ExchangeLRInsideShape

/-! Both diagonal block dimensions of an ordinary input grow along the arms. -/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Inside

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} {n k m : ℕ} {a : ι → Fin k → ℕ}

private theorem count_step {p : Fin k → Fin (n+1)} (h : StrictMono p) (j : Fin n) :
    count p j.succ ≤ count p j.castSucc + 1 := by
  by_contra! e
  have c := count_le p j.succ
  let u : Fin k := ⟨count p j.castSucc,by omega⟩
  let v : Fin k := ⟨count p j.castSucc + 1,by omega⟩
  have l := h (show u < v from Nat.lt_succ_self _)
  have b : p v ≤ j.succ := (before_count h _ _).mp e
  have d : p u ≤ j.castSucc := Fin.le_castSucc_iff.mpr (l.trans_le b)
  exact (Nat.lt_irrefl _) ((before_count h _ _).mpr d)

variable [Fintype ι]

theorem increasing (s : Shape a n m) : Increasing (ranks (heights s) k) := by
  rintro ⟨i,_|j⟩
  · change (count (mark s i) (Fin.last n) : ℤ) ≤ (k : ℤ)
    exact Int.ofNat_le.mpr (count_le (mark s i) _)
  change (count (mark s i) j.castSucc : ℤ) ≤ (count (mark s i) j.succ : ℤ)
  exact Int.ofNat_le.mpr (count_mono (mark s i) Fin.castSucc_lt_succ.le)

theorem increasing_complement (s : Shape a n m) :
    Increasing (dims ι n - ranks (heights s) k) := by
  rintro ⟨i,_|j⟩
  · change (n : ℤ) - count (mark s i) (Fin.last n) ≤ n - k
    simp [count,Fin.le_last]
  change (j.val : ℤ) - ↑(count (mark s i) j.castSucc) ≤
    ↑j.succ.val - ↑(count (mark s i) j.succ)
  have h := count_step (mark_strict s i) j
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
  omega

end ThreePlane.Exchange.Algorithm.Inside
