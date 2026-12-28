module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

/-!
# A gap-aware count of ordered centers

The test is a callback, so a discarded position is never evaluated.
After a hit, skip the forbidden interval above it. Before the first
hit, if the remaining interval can fit at most one position, use the
known existence of a hit and stop immediately.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

def hits (test : ℕ → Bool) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter fun i => test i

theorem mem_hits {test : ℕ → Bool} {lo hi i : ℕ} :
    i ∈ hits test lo hi ↔ (lo ≤ i ∧ i < hi) ∧ test i = true := by
  simp [hits]

def Spaced (test : ℕ → Bool) (g lo hi : ℕ) : Prop :=
  ∀ i ∈ hits test lo hi, ∀ j ∈ hits test lo hi, i < j → i + g + 1 ≤ j

variable {test : ℕ → Bool} {g lo hi : ℕ}

theorem Spaced.shrink (h : Spaced test g lo hi) {p : ℕ} (e : lo ≤ p) :
    Spaced test g p hi := by
  have u (i : ℕ) (a : i ∈ hits test p hi) : i ∈ hits test lo hi := by
    obtain ⟨⟨b,c⟩,d⟩ := mem_hits.mp a
    exact mem_hits.mpr ⟨⟨e.trans b,c⟩,d⟩
  exact fun i a j b => h i (u i a) j (u j b)

theorem Spaced.unique (h : Spaced test g lo hi) (tight : hi ≤ lo + g + 1)
    (pos : (hits test lo hi).Nonempty) : (hits test lo hi).card = 1 := by
  obtain ⟨x,hx⟩ := pos
  obtain ⟨⟨a,b⟩,_⟩ := mem_hits.mp hx
  apply Finset.card_eq_one.mpr
  refine ⟨x,Finset.ext fun i => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨⟨c,d⟩,_⟩ := mem_hits.mp hy
    have l := h x hx i hy
    have r := h i hy x hx
    omega
  exact fun e => e.symm ▸ hx

theorem Spaced.insert (h : Spaced test g lo hi) (lt : lo < hi) (yes : test lo = true) :
    hits test lo hi = insert lo (hits test (lo + g + 1) hi) := by
  have hlo : lo ∈ hits test lo hi := mem_hits.mpr ⟨⟨le_rfl,lt⟩,yes⟩
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro u
    rcases (mem_hits.mp u).1.1.eq_or_lt with e|e
    · exact .inl e.symm
    exact .inr (mem_hits.mpr ⟨⟨h lo hlo i u e,(mem_hits.mp u).1.2⟩,(mem_hits.mp u).2⟩)
  rintro (rfl | u)
  · exact hlo
  obtain ⟨⟨a,b⟩,c⟩ := mem_hits.mp u
  exact mem_hits.mpr ⟨⟨by omega,b⟩,c⟩

/-- Minimum spacing is `g+1`. When `seen` is false, at least one hit
must remain in the given half-open interval. -/
def census (test : ℕ → Bool) (g hi lo : ℕ) (seen : Bool) : ℕ :=
  if hi ≤ lo then 0
  else if seen = false ∧ hi ≤ lo + g + 1 then 1
  else if test lo then 1 + census test g hi (lo + g + 1) true
  else census test g hi (lo + 1) seen
termination_by hi - lo
decreasing_by all_goals omega

theorem census_eq (h : Spaced test g lo hi) {seen : Bool}
    (live : seen = false → (hits test lo hi).Nonempty) :
    census test g hi lo seen = (hits test lo hi).card := by
  induction lo, seen using census.induct test g hi with
  | case1 lo seen done =>
    rw [census,ite_eq_left done]
    simp [hits, Finset.Ico_eq_empty_of_le done]
  | case2 lo seen more tight =>
    rw [census,ite_eq_right more,ite_eq_left tight,h.unique tight.2 (live tight.1)]
  | case3 lo seen more back yes ih =>
    have ne : lo ∉ hits test (lo + g + 1) hi := by rw [mem_hits]; omega
    rw [census,ite_eq_right more,ite_eq_right back,ite_eq_left yes,
      ih (h.shrink (by omega)) (by simp),h.insert (by omega) yes,
      Finset.card_insert_of_notMem ne, Nat.add_comm]
  | case4 lo seen more back no ih =>
    have e : hits test lo hi = hits test (lo + 1) hi := by
      ext i
      rw [mem_hits,mem_hits]
      by_cases eq : i = lo
      · simp [eq,no]
      exact and_congr (by omega) Iff.rfl
    rw [census,ite_eq_right more,ite_eq_right back,ite_eq_right no,e]
    exact ih (h.shrink (by omega)) (e ▸ live)

end ThreePlane.Compute.LR.Certificate
