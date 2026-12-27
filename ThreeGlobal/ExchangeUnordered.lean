module

public import ThreeGlobal.ExchangeUnorderedDecode
public import ThreeGlobal.ExchangeUnorderedFlags
public import ThreeGlobal.ExchangeGenericArithmetic

/-!
# The numerical recognition problem for unordered rows

The flag variables are independent over arbitrary characteristic-zero
constants. Each accepted input has one proper realizing shape valid
for all such constants. Rejection excludes every such problem,
including boundary rectangles or empty conditions.
-/

@[expose] public section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} {cs : List ℕ} {v : ℕ}
    {xs : List (ℕ × ℕ)}

/-- On any actual solution, the two permutation images give the
same answer after any reordering of the positive counts. -/
theorem schubert_decode_unordered (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m)) (p : cs.Perm (flagCounts s P)) :
    ∃ xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      decodeUnordered cs ((imageOrder (geometricAction K n m a)).factorization 2) = some xs ∧
      decodeUnordered cs ((imageOrder (incidenceAction K n m a)).factorization 2) = some xs := by
  obtain ⟨xs,g,i,h⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  rw [h] at p
  exact ⟨xs,g,i,g.decode_unordered p,i.decode_unordered p⟩

/-- An exact test for the entire list and for its feasibility on both
actions. One shape realizes each accepted pair of numerical inputs. -/
theorem schubert_unordered_iff :
    decodeUnordered cs v = some xs ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ) (s : Shape a n m),
      0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
        (imageOrder (geometricAction K n m a)).factorization 2 = v ∧
        (imageOrder (incidenceAction K n m a)).factorization 2 = v ∧
        0 < genericDegree K n m a ∧
        ∀ P : ↥(solutions (geometricCell K ι n) a m), cs.Perm (flagCounts s P) := by
  constructor
  · intro dec
    obtain ⟨valid,perm,eq⟩ := decodeUnordered_eq_some_iff.mp dec
    obtain ⟨G,Ω,grp,π,h⟩ := tower_exists xs valid
    obtain ⟨ι,ft,n,m,k,a,s,hk,hm,all,ok⟩ := (arithmetic_classification π).mp h.full
    refine ⟨ι,ft,n,m,k,a,s,hk,hm,all,fun K _ _ => ?_⟩
    obtain ⟨hd,⟨_,g⟩,⟨_,i⟩⟩ := ok K
    have tg := h.transfer g.symm
    have ti := h.transfer i.symm
    refine ⟨tg,ti,by rwa [tg.order],by rwa [ti.order],hd,fun P => ?_⟩
    obtain ⟨ys,t,_,f⟩ := arithmetic_of_shape s hd
    rw [f,t.unique tg]
    exact perm
  rintro ⟨ι,ft,n,m,k,a,s,_,_,_,ok⟩
  obtain ⟨g,_,eq,_,hd,perm⟩ := ok ℚ
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hd).1
  obtain ⟨_,u,_,d,_⟩ := schubert_decode_unordered s P (perm P)
  rwa [eq,u.unique g] at d

/-- Even permitting arbitrary shapes at a fixed field cannot produce
an input rejected by the decoder. -/
theorem schubert_unordered_none (K : Type) [Field K] [CharZero K] :
    decodeUnordered cs v = none ↔
    ¬ ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ) (s : Shape a n m)
      (P : ↥(solutions (geometricCell K ι n) a m)), cs.Perm (flagCounts s P) ∧
        ((imageOrder (geometricAction K n m a)).factorization 2 = v ∨
          (imageOrder (incidenceAction K n m a)).factorization 2 = v) := by
  constructor
  · rintro no ⟨ι,ft,n,m,k,a,s,P,h,e⟩
    obtain ⟨_,_,_,g,i⟩ := schubert_decode_unordered s P h
    rcases e with e|e
    · rw [e,no] at g; contradiction
    rw [e,no] at i
    contradiction
  intro no
  cases h : decodeUnordered cs v with
  | none => rfl
  | some xs =>
    obtain ⟨ι,ft,n,m,k,a,s,_,_,_,ok⟩ := schubert_unordered_iff.mp h
    obtain ⟨_,_,e,_,hd,perm⟩ := ok K
    obtain ⟨P⟩ := (Nat.card_pos_iff.mp hd).1
    exact False.elim (no ⟨ι,ft,n,m,k,a,s,P,perm P,.inl e⟩)

end ThreePlane.Place
