module

public import ThreeGlobal.ExchangeEliminateBinary

/-!
# Counting by doubling without a supplied upper bound

For a test accepting exactly 0 through v, query 1, 2, 4, ... until the
first rejection. A rejection of 1 settles zero. Otherwise the last yes
and the first no enclose exactly a power of two many candidate values.
Bisect this half-open interval down to a singleton.

Both loops are tail recursive and build one reversed list of actual
queries. The answer includes its length. The proof of termination uses
a rejected exponent in Prop. There is no preliminary search for a bound.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

variable {p : ℕ → Bool} {v : ℕ}

/-- The stopping proof is erased. No value of v is supplied to the search. -/
theorem double_stops (ok : ∀ t, p t = true ↔ t ≤ v) : ∃ t : ℕ, p (2^t) ≠ true := by
  refine ⟨v.log2 + 1,fun yes => ?_⟩
  have lt : v < 2^(v.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) v
  exact (Nat.not_le_of_gt lt) ((ok _).mp yes)

namespace Doubling

/-- Bisect a block of width 2^bits. The accumulator is in reverse order. -/
def block (p : ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, lo, _, seen => (lo, seen.reverse)
  | n+1, lo, width, seen =>
    let half := width / 2
    let mid := lo + half
    block p n (if p mid then mid else lo) half (mid :: seen)

/-- A cursor carries only the exponent and the current power at runtime. -/
structure Cursor (p : ℕ → Bool) (_ : ∃ t : ℕ, p (2^t) ≠ true) where
  index : ℕ
  value : ℕ
  power : value = 2^index
  past : ∀ j < index, p (2^j) = true

variable {h : ∃ t : ℕ, p (2^t) ≠ true}

def Cursor.next (c : Cursor p h) (yes : p c.value = true) : Cursor p h where
  index := c.index + 1
  value := c.value * 2
  power := by rw [c.power,Nat.pow_succ]
  past := by
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
    · rwa [← c.power]
    exact c.past j lt

/-- Every cursor index is at most any rejected exponent. -/
instance cursorOrder (p : ℕ → Bool) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    WellFoundedRelation (Cursor p h) where
  rel a b := b.index < a.index
  wf := by
    obtain ⟨e,stop⟩ := (show ∃ t : ℕ, p (2^t) ≠ true from h)
    apply Subrelation.wf (h₂ := (measure (fun a : Cursor p h => e - a.index)).wf)
    intro a b lt
    have le : a.index ≤ e := le_of_not_gt (fun gt => stop (a.past e gt))
    change b.index < a.index at lt
    change e - a.index < e - b.index
    omega

def grow (c : Cursor p h) (seen : List ℕ) : ℕ × List ℕ :=
  let acc := c.value :: seen
  if yes : p c.value then grow (c.next yes) acc
  else match c.index with
    | 0 => (0,acc.reverse)
    | n+1 =>
      let lo := c.value / 2
      block p n lo lo acc
termination_by c
decreasing_by exact Nat.lt_succ_self c.index

def run (p : ℕ → Bool) (h : ∃ t : ℕ, p (2^t) ≠ true) : ℕ × List ℕ :=
  grow (p := p) (h := h) ⟨0,1,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩ []

/-- The block probes strictly interior points only. Keeping the earlier
probes outside the open interval proves that no query is repeated. -/
private theorem block_spec (ok : ∀ t, p t = true ↔ t ≤ v)
    (n lo : ℕ) (seen : List ℕ) (low : lo ≤ v) (high : v < lo + 2^n)
    (nd : seen.Nodup) (out : ∀ z ∈ seen, z ≤ lo ∨ lo + 2^n ≤ z) :
    let r := block p n lo (2^n) seen
    r.1 = v ∧ r.2.length = seen.length + n ∧ r.2.Nodup ∧
      (∀ z ∈ seen, z ∈ r.2) ∧
      ∀ z ∈ r.2, z ∈ seen ∨ lo < z ∧ z < lo + 2^n := by
  induction n generalizing lo seen with
  | zero =>
    rw [Nat.pow_zero] at high
    simp only [block,List.length_reverse,(List.reverse_perm seen).nodup_iff,List.mem_reverse]
    exact ⟨by omega,rfl,nd,fun _ hz => hz,fun _ hz => .inl hz⟩
  | succ n ih =>
    rw [Nat.pow_succ] at high out
    let w := 2^n
    let mid := lo + w
    let start := if p mid then mid else lo
    have pos : 0 < w := Nat.pow_pos (by decide)
    have a : lo ≤ start ∧ start ≤ v ∧ v < start+w ∧ start ≤ mid ∧
        (mid ≤ start ∨ start+w ≤ mid) := by
      unfold start
      simp only [ok]
      unfold mid w at *
      split <;> omega
    have fresh : mid ∉ seen := by
      intro hz
      have e := out mid hz
      unfold mid w at *
      omega
    have away : ∀ z ∈ mid :: seen, z ≤ start ∨ start + 2^n ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact a.2.2.2.2
      have e := out z hz
      unfold mid w at *
      omega
    obtain ⟨eq,len,unique,keep,new⟩ := ih start (mid::seen) a.2.1 a.2.2.1
      (List.nodup_cons.mpr ⟨fresh,nd⟩) away
    rw [Nat.pow_succ,block,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    refine ⟨eq,?_,unique,fun z hz => keep z (List.mem_cons_of_mem _ hz),fun z hz => ?_⟩
    · rw [List.length_cons] at len
      exact len.trans (by omega)
    rcases new z hz with hz|hz
    · rcases List.mem_cons.mp hz with rfl|hz
      · right
        unfold mid w at *
        omega
      exact .inl hz
    right
    unfold mid w at *
    omega

/-- The largest probe is exactly the first rejected power. -/
def largest (v : ℕ) := if v = 0 then 1 else 2^(v.log2+1)

private theorem grow_spec (ok : ∀ t, p t = true ↔ t ≤ v)
    (c : Cursor p h) (seen : List ℕ) (len : seen.length = c.index) (nd : seen.Nodup)
    (past : ∀ z ∈ seen, 1 ≤ z ∧ z*2 ≤ c.value) :
    let r := grow c seen
    r.1 = v ∧ r.2.length = (if v = 0 then 1 else 2*v.log2+2) ∧ r.2.Nodup ∧
      largest v ∈ r.2 ∧ ∀ z ∈ r.2, 1 ≤ z ∧ z ≤ largest v := by
  induction c using (cursorOrder p h).wf.induction generalizing seen with
  | h c ih =>
    have pos : 0 < c.value := c.power.symm ▸ Nat.pow_pos (by decide)
    have fresh : c.value ∉ seen := by
      intro e
      have := past _ e
      omega
    have nextNd := List.nodup_cons.mpr ⟨fresh,nd⟩
    rw [grow]
    dsimp only
    split
    next yes =>
      refine ih (c.next yes) (Nat.lt_succ_self c.index) (c.value::seen)
        (by rw [List.length_cons,len]; rfl) nextNd ?_
      intro z hz
      change 1 ≤ z ∧ z*2 ≤ c.value*2
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨pos,le_rfl⟩
      have := past _ hz
      omega
    next no =>
      have high : v < c.value := lt_of_not_ge (fun le => no ((ok _).mpr le))
      have q := c.power
      cases e : c.index with
      | zero =>
        rw [e,Nat.pow_zero] at q
        have vz : v = 0 := by omega
        have sz : seen = [] := List.length_eq_zero_iff.mp (len.trans e)
        simp [sz,q,vz,largest]
      | succ n =>
        rw [e,Nat.pow_succ] at q
        have low := (ok _).mp (c.past n (by omega))
        have nz : v ≠ 0 := by have : 0 < 2^n := Nat.pow_pos (by decide); omega
        have lg : v.log2 = n := by
          rw [Nat.log2_eq_log_two]
          exact (Nat.log_eq_iff (.inr ⟨by decide,nz⟩)).mpr
            ⟨low,by rw [Nat.pow_succ,← q]; exact high⟩
        have big : largest v = c.value := by rw [largest,ite_eq_right nz,lg,Nat.pow_succ,← q]
        have half : c.value / 2 = 2^n := by omega
        have away : ∀ z ∈ c.value::seen, z ≤ 2^n ∨ 2^n + 2^n ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · omega
          have := past z hz
          omega
        obtain ⟨eq,size,unique,keep,new⟩ := block_spec ok n (2^n) (c.value::seen) low
          (by omega) nextNd away
        dsimp only
        rw [half,ite_eq_right nz,big,lg]
        refine ⟨eq,?_,unique,keep _ List.mem_cons_self,fun z hz => ?_⟩
        · rw [List.length_cons,len,e] at size
          exact size.trans (by omega)
        rcases new z hz with hz|hz
        · rcases List.mem_cons.mp hz with rfl|hz
          · exact ⟨pos,le_rfl⟩
          have := past z hz
          omega
        omega

theorem run_spec (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    let r := run p h
    r.1 = v ∧ r.2.length = (if v = 0 then 1 else 2*v.log2+2) ∧ r.2.Nodup ∧
      largest v ∈ r.2 ∧ ∀ z ∈ r.2, 1 ≤ z ∧ z ≤ largest v :=
  grow_spec ok (h := h) ⟨0,1,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩ [] rfl
    (by simp) (by simp)

end Doubling

/-- Threshold value and number of calls to p, in one execution. -/
def double (p : ℕ → Bool) (h : ∃ t : ℕ, p (2^t) ≠ true) : ℕ × ℕ :=
  let r := Doubling.run p h
  (r.1,r.2.length)

/-- The query list in execution order. -/
def doubleQueries (p : ℕ → Bool) (h : ∃ t : ℕ, p (2^t) ≠ true) : List ℕ :=
  (Doubling.run p h).2

theorem double_length (p : ℕ → Bool) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    (double p h).2 = (doubleQueries p h).length := rfl

theorem double_zero (no : p 1 ≠ true) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    double p h = (0,1) ∧ doubleQueries p h = [1] := by
  have e : Doubling.run p h = (0,[1]) := by
    rw [Doubling.run,Doubling.grow]
    simp [no]
  rw [double,doubleQueries,e]
  exact ⟨rfl,rfl⟩

theorem double_exact (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    (double p h).1 = v ∧ (double p h).2 = (if v = 0 then 1 else 2*v.log2 + 2) :=
  ⟨(Doubling.run_spec ok h).1,(Doubling.run_spec ok h).2.1⟩

theorem double_spec (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    (double p h).1 = v ∧ (double p h).2 ≤ 2 * v.log2 + 2 := by
  obtain ⟨a,b⟩ := double_exact ok h
  rw [a,b]
  split <;> omega

theorem double_nodup (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    (doubleQueries p h).Nodup := (Doubling.run_spec ok h).2.2.1

theorem double_max (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    Doubling.largest v ∈ doubleQueries p h ∧
      ∀ t ∈ doubleQueries p h, 1 ≤ t ∧ t ≤ Doubling.largest v :=
  (Doubling.run_spec ok h).2.2.2

theorem double_bound (ok : ∀ t, p t = true ↔ t ≤ v) (h : ∃ t : ℕ, p (2^t) ≠ true) :
    ∀ t ∈ doubleQueries p h, 1 ≤ t ∧ t ≤ max 1 (2*v) := by
  intro t ht
  obtain ⟨lo,hi⟩ := (double_max ok h).2 t ht
  refine ⟨lo,hi.trans ?_⟩
  rw [Doubling.largest]
  split
  · exact le_max_left _ _
  next nz =>
    rw [Nat.pow_succ,Nat.log2_eq_log_two,Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ nz)) (le_max_right _ _)

end ThreePlane.Compute.Eliminate
