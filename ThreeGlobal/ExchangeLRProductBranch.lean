module

public import ThreeGlobal.ExchangeLRProductPower
public import ThreeGlobal.ExchangeLRProductCenters
public import ThreeGlobal.ExchangePieriLow

/-!
# Classifying towers from a degree and a center test

The first stage uses no pair test at all. It recognizes degree zero,
degree one, the profile-gap bound of one orbital, and prime degree.
If it declines, count the off-diagonal centers and decide whether the
normalized arithmetic data have a unique realization. The center test
is called only when the first stage declines.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Frame ThreePlane.Place ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Bridge

def early (k m f d : ℕ) : Bool :=
  decide (d ≤ 1 ∨ min k m ≤ 3 ∨ (f ≤ 3 ∧ min k m ≤ 5)) || decide d.Prime

theorem early_iff (k m f d : ℕ) :
    early k m f d = true ↔ d ≤ 1 ∨ min k m ≤ 3 ∨ (f ≤ 3 ∧ min k m ≤ 5) ∨ d.Prime := by
  simp only [early,Bool.or_eq_true,decide_eq_true_eq,or_assoc]

def byRank (d r : ℕ) : Option Answer :=
  match infer d r with
  | .one xs => some (.positive d xs)
  | _ => none

/-- With correct inputs, a miss means several normalized tower lists have the same numbers. -/
def check (k m f d : ℕ) (test : ℕ → Bool) : Option Answer :=
  if early k m f d then some (Pieri.single d) else byRank d (rank k m f test)

def Ambiguous (d r : ℕ) := ∃ x y, Fits d r x ∧ Fits d r y ∧ x ≠ y

variable {d r : ℕ} {xs : Levels}

theorem byRank_eq (hd : 0 < d) (h : Fits d r xs) :
    byRank d r = some (.positive d xs) ∨ (byRank d r = none ∧ Ambiguous d r) := by
  rw [byRank,infer_eq]
  cases e : search d r with
  | zero =>
    have t := search_exact hd r
    rw [e] at t
    exact (t xs h).elim
  | one u =>
    have eq := ((search_one_iff hd).mp e xs).mp h
    subst u
    exact .inl rfl
  | many => exact .inr ⟨rfl,(search_many hd).mp e⟩

theorem byRank_unique (hd : 0 < d) :
    byRank d r = some (.positive d xs) ↔ ∀ ys, Fits d r ys ↔ ys = xs := by
  rw [← search_one_iff hd,byRank,infer_eq]
  cases search d r <;> simp

variable {ι : Type} [Fintype ι] [Encodable ι] {k n m : ℕ} {p : ι → Fin k → ℕ}

theorem early_sound (s : Shape p n m) (deg : genericDegree ℚ n m p = d)
    (hit : early k m (Fintype.card ι) d = true) :
    answer (compute s) = Pieri.single d := by
  subst d
  by_cases zero : genericDegree ℚ n m p = 0
  · rw [(compute_eq_none ℚ s).mpr zero,zero]; rfl
  by_cases one : genericDegree ℚ n m p = 1
  · rw [(compute_eq_nil ℚ s).mpr one,one]; rfl
  rw [early_iff] at hit
  rcases hit with small|low|few|prime
  · omega
  · exact Pieri.compute_low ℚ s (.inl low)
  · exact Pieri.compute_low ℚ s (.inr few)
  obtain ⟨ys,g,i,_⟩ := arithmetic_of_shape s prime.pos
  have eq : genericDegree ℚ n m p = towerDegree ys := g.degree
  have e := Local.tower_prime g.parameters (eq ▸ prime)
  rw [← eq] at e
  rw [(compute_eq_some ℚ s ys).mpr ⟨g,i⟩,answer,Pieri.single,ite_eq_right zero,
    ite_eq_right one,e]
  simp

variable [DecidableEq ι] {test : ℕ → Bool}

theorem check_spec (s : Shape p n m) (deg : genericDegree ℚ n m p = d)
    (oracle : Oracle s test) :
    check k m (Fintype.card ι) d test = some (answer (compute s)) ∨
      (check k m (Fintype.card ι) d test = none ∧ 1 < d ∧
        Ambiguous d (rank k m (Fintype.card ι) test)) := by
  rw [check]
  split
  next hit => exact .inl (congrArg some (early_sound s deg hit).symm)
  next miss =>
    have many : 1 < d := lt_of_not_ge fun e => miss ((early_iff ..).mpr (.inl e))
    obtain ⟨ys,g,i,_⟩ := arithmetic_of_shape s (K := ℚ) (by omega)
    have eq : d = towerDegree ys := deg.symm.trans g.degree
    have off := rank_eq s (by omega) oracle g
    have fit : Fits d (rank k m (Fintype.card ι) test) ys :=
      ⟨g.parameters,eq.symm,off.symm⟩
    rcases byRank_eq (by omega) fit with h|⟨h,a⟩
    · rw [(compute_eq_some ℚ s ys).mpr ⟨g,i⟩,answer]
      exact .inl (by rw [h]; exact congrArg (fun t => some (Answer.positive t ys)) eq)
    exact .inr ⟨h,many,a⟩

theorem check_sound (s : Shape p n m) (deg : genericDegree ℚ n m p = d)
    (oracle : Oracle s test) {a : Answer}
    (hit : check k m (Fintype.card ι) d test = some a) : answer (compute s) = a := by
  rcases check_spec s deg oracle with h | h
  · exact Option.some.inj (h.symm.trans hit)
  rw [h.1] at hit
  contradiction

theorem rank_centers (s : Shape p n m) (many : 1 < genericDegree ℚ n m p)
    (oracle : Oracle s test) :
    rank k m (Fintype.card ι) test = (centers s).ncard - 1 := by
  obtain ⟨xs,g,_⟩ := arithmetic_of_shape s (Nat.zero_lt_of_lt many)
  rw [rank_eq s many oracle g, g.central_count s,Nat.add_sub_cancel]

omit [DecidableEq ι] [Encodable ι] in
private theorem early_unique (s : Shape p n m) (deg : genericDegree ℚ n m p = d)
    (many : 1 < d) (e : early k m (Fintype.card ι) d = true) :
    ¬ Ambiguous d ((centers s).ncard - 1) := by
  rintro ⟨x,y,hx,hy,ne⟩
  apply ne
  rw [early_iff] at e
  have low_or_prime : Pieri.low k m (Fintype.card ι) ∨ d.Prime := by
    rcases e with sm|lo|fe|pr
    · omega
    · exact .inl (.inl lo)
    · exact .inl (.inr fe)
    exact .inr pr
  rcases low_or_prime with h|prime
  · have g := (Pieri.level (K := ℚ) s h (by omega)).1
    have c : (centers s).ncard = 1+1 := g.central_count s
    rw [c,Nat.add_sub_cancel] at hx hy
    exact (fits_one.mp hx).2.trans (fits_one.mp hy).2.symm
  have fx := Local.tower_prime hx.1 (hx.2.1.symm ▸ prime)
  have fy := Local.tower_prime hy.1 (hy.2.1.symm ▸ prime)
  rw [hx.2.1] at fx
  rw [hy.2.1] at fy
  exact fx.trans fy.symm

/-- A miss is equivalent to genuine numerical ambiguity. This is a
statement about the degree and number of centers only. -/
theorem check_none_iff (s : Shape p n m) (deg : genericDegree ℚ n m p = d)
    (oracle : Oracle s test) :
    check k m (Fintype.card ι) d test = none ↔
      1 < d ∧ Ambiguous d ((centers s).ncard - 1) := by
  constructor
  · intro miss
    rcases check_spec s deg oracle with h|⟨_,many,a⟩
    · rw [miss] at h
      contradiction
    rw [rank_centers s (by omega) oracle] at a
    exact ⟨many,a⟩
  rintro ⟨many,a⟩
  have late : ¬ early k m (Fintype.card ι) d = true := fun h =>
    early_unique s deg many h a
  rw [check,ite_eq_right late,rank_centers s (by omega) oracle,byRank,infer_eq,
    (search_many (by omega : 0 < d)).mpr a]

end ThreePlane.Compute.LR.Certificate
