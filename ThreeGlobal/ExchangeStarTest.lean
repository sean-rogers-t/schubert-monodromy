module

public import ThreeGlobal.ExchangeRowSolve
public import ThreeGlobal.ExchangePairCounts

/-! A single center replaces all the first factors of ordered pairs.
Queries of positive size count equally distant neighbors without
knowing the degree, or choosing any geometric coordinates. -/

@[expose] public section
namespace ThreePlane.Compute.Star

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] {k m n c i : ℕ} {a : ι → Fin k → ℕ}

/-- Distance zero for the anchor, i+1 for all the other slots. -/
def pattern (hi : i < k) (c : ℕ) (p : Fin (c+1)) : Fin (k+1) :=
  if p.val = 0 then 0 else ⟨i+1,Nat.succ_lt_succ hi⟩

theorem pattern_succ (hi : i < k) (q : Fin c) :
    (pattern hi c q.succ).val = i+1 := by simp [pattern]

omit [Fintype ι] in
/-- No genericity or transitivity needed in this combinatorial step. -/
theorem around {E : Type} [Field E] (g : ι → Frame E (Fin n)) (hi : i < k) :
    Row.Realizes g a m (some (pattern hi c)) ↔
      ∃ P : ↥(solutions g a m),
        Nonempty (Fin c ↪ {Q : ↥(solutions g a m) // k - Module.finrank E ↥(P.val ⊓ Q.val) = i+1}) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f 0,⟨⟨fun q => ⟨f q.succ,?_⟩,?_⟩⟩⟩
    · exact (h 0 q.succ _ rfl rfl).trans (pattern_succ hi q)
    · intro j t eq
      exact Fin.succ_injective c (f.injective (congrArg Subtype.val eq))
  rintro ⟨P,⟨f⟩⟩
  let tail := fun j => (f j).val
  have avoid : P ∉ Set.range tail := by
    rintro ⟨j,hj⟩
    have e := (f j).property
    have h0 : k - Module.finrank E ↥(P.val ⊓ (f j).val.val) = 0 := by
      rw [show (f j).val = P from hj]
      rw [inf_idem,P.property.1,Nat.sub_self]
    omega
  have inj : Function.Injective tail := fun _ _ h => f.injective (Subtype.ext h)
  refine ⟨⟨Fin.cons P tail,Fin.cons_injective_of_injective avoid inj⟩,?_⟩
  rintro p q d hd hp
  obtain rfl := Option.some.inj hd
  have e : p = 0 := Fin.ext hp
  subst p
  cases q using Fin.cases with
  | zero =>
    change k - Module.finrank E ↥(P.val ⊓ P.val) = (pattern hi c 0).val
    rw [inf_idem,P.property.1,Nat.sub_self]
    rfl
  | succ q =>
    rw [pattern_succ]
    exact (f q).property

variable [Encodable ι]

def test (n m : ℕ) (a : ι → Fin k → ℕ) (i c : ℕ) : Bool :=
  if c = 0 then true
  else if hi : i < k then Row.test n m a (c+1) (some (pattern hi c))
  else false

/-- The quotient convention 0/0 = 0 covers empty problems. -/
theorem test_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (i c : ℕ) :
    test n m a i c = true ↔
      c ≤ pairCount K n m a (i+1) / pairCount K n m a 0 := by
  rw [test]
  split
  next e => simp [e]
  next pos =>
    split
    next hi =>
      rw [Row.test_iff K s,around]
      let Ω := ↥(solutions (geometricCell K ι n) a m)
      let : Finite Ω := (geometric_cell_finite K s).1
      have eq (P : Ω) :
          Nonempty (Fin c ↪ {Q : Ω // k - (profile P Q).1 = i+1}) ↔
          c ≤ pairCount K n m a (i+1) / pairCount K n m a 0 := by
        rw [pairCount_quotient s P]
        let : Fintype {Q : Ω // k - (profile P Q).1 = i+1} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact ⟨fun ⟨f⟩ => (Fintype.card_fin c).symm.trans_le
            (Fintype.card_le_of_injective f f.injective),
          fun h => Function.Embedding.nonempty_of_card_le ((Fintype.card_fin c).trans_le h)⟩
      refine ⟨fun ⟨P,h⟩ => (eq P).mp h,fun h => ?_⟩
      have nonzero : pairCount K n m a 0 ≠ 0 := by
        intro e
        rw [e,Nat.div_zero] at h
        omega
      rw [pairCount_zero] at nonzero
      obtain ⟨P⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero nonzero)).1
      exact ⟨P,(eq P).mpr h⟩
    next hi =>
      rw [pairCount_above K _ _ _ (by omega),Nat.zero_div]
      simp [pos]

end ThreePlane.Compute.Star
