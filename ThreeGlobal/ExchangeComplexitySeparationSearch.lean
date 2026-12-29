module

public import ThreeGlobal.ExchangeComplexitySeparation
public import ThreeGlobal.ExchangeComplexityTicketRun

/-!
# Centers examined by the descending meeting search

The auxiliary recursion records each probe before branching on its
answer. Forgetting the record recovers the ordinary early-exit search.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι A : Type} {n k m d : ℕ} {r : VectorZ ι n}

/-- Ordinary profiles are unchanged by the saturation in Packed.run. -/
theorem closed (left : Inside.Increasing r)
    (right : Inside.Increasing (dims ι n - r)) : Saturate.close r = r := by
  funext v
  rcases v with _ | ⟨i,t⟩
  · rfl
  change Saturate.back r i t = _
  induction t using Fin.reverseInduction with
  | last =>
    rw [Saturate.last]
    have upper : r (some (i,Fin.last n)) ≤ r none := left (i,none)
    have lower : (n : ℤ) - r (some (i,Fin.last n)) ≤ (n : ℤ) - r none := right (i,none)
    omega
  | cast j ih =>
    rw [Saturate.prev, ih]
    have bound : (j.val : ℤ) - r (some (i,j.castSucc)) ≤
        (j.succ.val : ℤ) - r (some (i,j.succ)) := right (i,some j)
    rw [Fin.val_succ] at bound
    omega

def scan (probe : ℤ → Option A) (top : ℤ) : ℕ → List ℤ × Option A
  | 0 => ([], none)
  | n+1 => match probe top with
    | some a => ([top], some a)
    | none =>
      let tail := scan probe (top-1) n
      (top :: tail.1, tail.2)

theorem scan_snd (probe : ℤ → Option A) (top : ℤ) (len : ℕ) :
    (scan probe top len).2 = Joint.Fast.seek probe top len := by
  induction len generalizing top with
  | zero => rfl
  | succ n ih =>
    rw [scan, Joint.Fast.seek]
    cases probe top with
    | none => exact ih _
    | some _ => rfl

theorem scan_all (probe : ℤ → Option A) (t : ℕ)
    (fail : ∀ a : ℤ, 0 < a → a ≤ t → probe a = none) :
    scan probe t (t+1) = ((List.range (t+1)).reverse.map Nat.cast, probe 0) := by
  induction t with
  | zero =>
    rw [scan,Nat.cast_zero]
    cases probe 0 <;> rfl
  | succ t ih =>
    rw [scan, fail _ (by omega) le_rfl, List.range_succ, List.reverse_append]
    dsimp only
    rw [show ((t+1 : ℕ) : ℤ) - 1 = t by omega, ih (fun a pos le => fail a pos (by omega))]
    rfl

variable [DecidableEq ι] (kernel : Packed.Kernel) (e : Fin d ≃ ι)

/-- The bounded test used in the search inside Packed.base. -/
def probe (r : VectorZ ι n) (a : ℤ) : Option (VectorZ ι n) :=
  if Joint.Fast.meetMin r none ≤ a ∧ a ≤ r none - 2 then
    Packed.select kernel (DP.meetings r) e a
  else none

def search (r : VectorZ ι n) :=
  scan (probe kernel e r) (r none - 2) (r none - 2 - Joint.Fast.meetMin r none + 1).toNat

theorem search_snd (r : VectorZ ι n) :
    (search kernel e r).2 =
      Packed.seek kernel (DP.meetings r) e (Joint.Fast.meetMin r none, r none - 2) := by
  rw [search,scan_snd]
  rfl

variable [Fintype ι] {p : ι → Fin k → ℕ} {w : ι → ℕ}

omit [Fintype ι] in
theorem base_eq (r : VectorZ ι n) :
    (Packed.base kernel e r).get = (search kernel e r).2.getD 0 := by
  rw [Packed.base,Fast.memo_get,search_snd]

omit [DecidableEq ι] in
theorem ordinary_closed (s : Shape p n m) :
    Saturate.close (ranks (heights s) k) = ranks (heights s) k :=
  closed (Inside.increasing s) (Inside.increasing_complement s)

/-- The profile passed to the first base call, including both caches. -/
def initial (r : VectorZ ι n) :=
  (Fast.memo e (Saturate.close (Fast.memo e r).get)).get

omit [DecidableEq ι] in
theorem initial_eq (s : Shape p n m) :
    initial e (ranks (heights s) k) = ranks (heights s) k := by
  rw [initial, Fast.memo_get, Fast.memo_get, ordinary_closed]

/-- At a separated input the search at the first reduction tests every
center k−2, k−3, ..., 0. The final answer is the result at zero. -/
theorem full_search (s : Shape p n m) (width : Width p w)
    (room : k + ∑ i, w i ≤ m) (hk : 2 ≤ k) :
    search kernel e (initial e (ranks (heights s) k)) =
      ((List.range (k-2+1)).reverse.map Nat.cast,
        Packed.select kernel (DP.meetings (ranks (heights s) k)) e 0) := by
  let r := ranks (heights s) k
  have dim : ranks (heights s) k none = k := rfl
  have start : Joint.Fast.meetMin r none = 0 := by
    change max 0 ((k : ℤ) + k - n) = 0
    have := s.size
    omega
  rw [initial_eq, search, start, dim, show (k : ℤ) - 2 = ↑(k-2 : ℕ) by omega,
    show ((↑(k-2 : ℕ) : ℤ) - 0 + 1).toNat = k-2+1 by omega, scan_all]
  · rw [probe, start, dim, ite_eq_left (by omega)]
  intro a pos le
  rw [probe]
  split
  · exact miss kernel s width room e pos (by omega)
  rfl

/-- All bounded trials are actually probed. At these centers the
guard in the probe invokes the unguarded selector. -/
theorem tested (s : Shape p n m) (width : Width p w)
    (room : k + ∑ i, w i ≤ m) {a : ℤ} (lo : 0 ≤ a) (hi : a ≤ (k : ℤ)-2) :
    let r := initial e (ranks (heights s) k)
    a ∈ (search kernel e r).1 ∧
      (Joint.Fast.meetMin r none ≤ a ∧ a ≤ r none - 2) ∧
      probe kernel e r a = Packed.select kernel (DP.meetings r) e a := by
  dsimp only
  rw [full_search kernel e s width room (by omega),initial_eq]
  have guard : Joint.Fast.meetMin (ranks (heights s) k) none ≤ a ∧
      a ≤ ranks (heights s) k none - 2 := by
    refine ⟨?_,hi⟩
    change max 0 ((k : ℤ) + k - n) ≤ a
    have := s.size
    omega
  refine ⟨List.mem_map.mpr ⟨a.toNat,?_,by omega⟩,guard,?_⟩
  · rw [List.mem_reverse, List.mem_range]
    omega
  rw [probe,ite_eq_left guard]

end ThreePlane.Compute.LR.Separation
