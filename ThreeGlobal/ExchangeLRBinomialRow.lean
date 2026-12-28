module

public import ThreeGlobal.ExchangeLRVander

/-! Generate all the binomials for one sweep event by exact divisions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

def stream (step : ℕ → ℕ → ℕ) (s : ℤ) : ℕ → ℕ → ℕ → ℤ → Array ℤ → Array ℤ
  | 0, _, _, _, a => a
  | r+1, i, c, a, t => stream step s r (i+1) (step i c) (a*s) (t.push (a*c))

theorem stream_eq (step : ℕ → ℕ → ℕ) (s : ℤ) (f : ℕ → ℕ)
    (advance : ∀ i, step i (f i) = f (i+1))
    (r i : ℕ) (t : Array ℤ) :
    stream step s r i (f i) (s^i) t =
      t ++ Array.ofFn fun j : Fin r => s^(i+j.val) * (f (i+j.val) : ℤ) := by
  induction r generalizing i t with
  | zero => simp [stream]
  | succ r ih =>
    rw [stream,advance,← pow_succ,ih]
    apply Array.toList_inj.mp
    simp only [Array.toList_append,Array.toList_push,Array.toList_ofFn,List.ofFn_succ,
      List.append_assoc,List.singleton_append,Fin.val_zero,Fin.val_succ,Nat.add_zero,
      Nat.add_succ,Nat.succ_add]

def falling (q r : ℕ) : Array ℤ :=
  stream (fun i c => c * (q-i) / (i+1)) (-1) r 0 1 1 #[]

def rising (x r : ℕ) : Array ℤ :=
  stream (fun i c => (x+i+1)*c / (i+1)) 1 r 0 1 1 #[]

theorem falling_eq (q r : ℕ) :
    falling q r = Array.ofFn fun j : Fin r => (-1 : ℤ)^j.val * (q.choose j.val : ℤ) := by
  have adv (i : ℕ) : q.choose i * (q-i) / (i+1) = q.choose (i+1) := by
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  simpa [falling] using stream_eq (fun i c => c * (q-i) / (i+1)) (-1)
    (q.choose ·) adv r 0 #[]

theorem rising_eq (x r : ℕ) :
    rising x r = Array.ofFn fun j : Fin r => ((x+j.val).choose j.val : ℤ) := by
  have adv (i : ℕ) : (x+i+1)*(x+i).choose i / (i+1) = (x+(i+1)).choose (i+1) := by
    rw [Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega), Nat.add_assoc]
  simpa [rising] using stream_eq (fun i c => (x+i+1)*c / (i+1)) 1
    (fun i => (x+i).choose i) adv r 0 #[]

end ThreePlane.Compute.LR.Signed.MITM
