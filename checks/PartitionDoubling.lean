import ThreeGlobal.ExchangeDoublingReplay

open ThreePlane.Compute.Eliminate

namespace PartitionDoubling

def oracle (v t : ℕ) := decide (t ≤ v)
theorem ok (v t : ℕ) : oracle v t = true ↔ t ≤ v := decide_eq_true_iff

def solve (v : ℕ) := double (oracle v) (double_stops (ok v))
def probes (v : ℕ) := doubleQueries (oracle v) (double_stops (ok v))

#guard solve 0 == (0,1)
#guard probes 0 == [1]
#guard probes 1 == [1,2]
#guard probes 2 == [1,2,4,3]
#guard probes 3 == [1,2,4,3]
#guard probes 4 == [1,2,4,8,6,5]
#guard probes 7 == [1,2,4,8,6,7]
#guard probes 8 == [1,2,4,8,16,12,10,9]
#guard probes 10 == [1,2,4,8,16,12,10,11]
#guard probes 13 == [1,2,4,8,16,12,14,13]
#guard probes 16 == [1,2,4,8,16,32,24,20,18,17]

def verify (v : ℕ) : Bool :=
  let (answer,calls) := solve v
  let trace := probes v
  answer == v && trace.length == calls &&
    calls == (if v = 0 then 1 else 2*v.log2+2) && trace.eraseDups == trace &&
    trace.all (fun t => decide (1 ≤ t ∧ t ≤ max 1 (2*v))) &&
    trace.max? == some (if v = 0 then 1 else 2^(v.log2+1))

#guard (List.range 4097).all verify
#guard solve (2^16384+7) == (2^16384+7,32770)
#guard solve (2^16384-1) == (2^16384-1,32768)

/-- A rejection somewhere need not include any power of two. -/
example : (∃ t : ℕ, decide (t ≠ 3) ≠ true) ∧ ¬ ∃ t : ℕ, decide (2^t ≠ (3:ℕ)) ≠ true := by
  refine ⟨⟨3,by decide⟩,?_⟩
  rintro ⟨n,h⟩
  have e : 2^n = (3:ℕ) := by simpa using h
  cases n with
  | zero => contradiction
  | succ n => rw [Nat.pow_succ] at e; omega

#check @double
#check @double_stops
#check @double_exact
#check @double_spec
#check @double_length
#check @double_bound
#print axioms double_stops
#print axioms double_spec
#print axioms double_zero
#print axioms double_exact
#print axioms double_length
#print axioms double_nodup
#print axioms double_max
#print axioms double_bound
def partialTest (t : ℕ) := [1,2,4,8,12,13].contains t
theorem partial_stops : ∃ t : ℕ, partialTest (2^t) ≠ true := ⟨4,by decide⟩

#guard !partialTest 0
#guard !partialTest 3
#guard doubleQueries partialTest partial_stops == probes 13
#guard double partialTest partial_stops == solve 13

def patched (t : ℕ) := decide (1 ≤ t ∧ t ≤ 13 ∨ 26 < t)
theorem patched_law (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ max 1 (2*13)) :
    patched t = true ↔ t ≤ 13 := by
  rw [patched,decide_eq_true_iff]
  omega
#guard double patched (double_local_stops patched_law) == (13,8)
#guard doubleQueries patched (double_local_stops patched_law) == probes 13
#print axioms double_replay
#print axioms double_local_stops
#print axioms double_local
end PartitionDoubling
