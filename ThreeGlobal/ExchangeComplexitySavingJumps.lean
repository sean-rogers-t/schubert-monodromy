module

public import ThreeGlobal.ExchangeComplexityRebate

/-!
# A distinct original row for each meeting jump

On an ordinary arm, both the intersection and its complementary rank
increase. Thus the jumps of the intersection select distinct prescribed
marks. This prevents charging a single favorable row several times.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ} {z : VectorZ ι n}

variable [Fintype ι]

private theorem reaches (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (i : ι) (t : Fin (n+1)) (j : Fin a) (hit : (j.val : ℤ) < z (some (i,t))) :
    ∃ r : Fin k, mark s i r ≤ t ∧ (j.val : ℤ) < z (some (i,mark s i r)) := by
  have up : Monotone (fun t => (heights s i t : ℤ) - z (some (i,t))) :=
    Fin.monotone_iff_le_succ.mpr (fun q => right (i,some q))
  have h : z (some (i,t)) ≤ heights s i t := (left.1 _).2
  have b : heights s i t ≤ k := count_le ..
  let r : Fin k := ⟨heights s i t - 1,by omega⟩
  have hr : r.val + 1 = heights s i t := Nat.sub_add_cancel (by omega)
  have le : mark s i r ≤ t := (before_count (mark_strict s i) r t).mp
    (show r.val < heights s i t by omega)
  have e : heights s i (mark s i r) = heights s i t := (count_mark (mark_strict s i) r).trans hr
  have u := up le
  dsimp only at u
  exact ⟨r,le,by omega⟩

private theorem jump (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (cen : z none = a) (i : ι) (j : Fin a) :
    ∃ r : Fin k, z (some (i,mark s i r)) = (j.val : ℤ) + 1 ∧
      ∀ t, (j.val : ℤ) < z (some (i,t)) ↔ mark s i r ≤ t := by
  have fin : heights s i (Fin.last n) = k := by simp [heights,Pair.count,Fin.le_last]
  have last : (heights s i (Fin.last n) : ℤ) - z (some (i,Fin.last n)) ≤
      (k : ℤ) - z none := right (i,none)
  obtain ⟨b,_,hb⟩ := reaches s left right i (Fin.last n) j (by omega)
  let S := Finset.univ.filter fun r => (j.val : ℤ) < z (some (i,mark s i r))
  have ne : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  let r := S.min' ne
  have pos : (j.val : ℤ) < z (some (i,mark s i r)) := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have least (q : Fin k) (h : (j.val : ℤ) < z (some (i,mark s i q))) : r ≤ q :=
    S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨r,?_,?_⟩
  · have hr : heights s i (mark s i r) = r.val + 1 := count_mark (mark_strict s i) r
    by_cases zero : r.val = 0
    · have h : z (some (i,mark s i r)) ≤ heights s i (mark s i r) := (left.1 _).2
      omega
    let q : Fin k := ⟨r.val-1,by omega⟩
    have hq : q.val + 1 = r.val := Nat.sub_add_cancel (by omega)
    have lt : q < r := by change q.val < r.val; omega
    have no := mt (least q) lt.not_ge
    have up : Monotone (fun t => (heights s i t : ℤ) - z (some (i,t))) :=
      Fin.monotone_iff_le_succ.mpr (fun x => right (i,some x))
    have u := up (mark_strict s i lt).le
    have hq' : heights s i (mark s i q) = r.val := (count_mark (mark_strict s i) q).trans hq
    dsimp only at u
    omega
  intro t
  constructor
  · intro h
    obtain ⟨q,l,m⟩ := reaches s left right i t j h
    exact ((mark_strict s i).monotone (least q m)).trans l
  have up : Monotone (fun t => z (some (i,t))) :=
    Fin.monotone_iff_le_succ.mpr (fun q => left.2 (i,some q))
  exact fun h => pos.trans_le (up h)

theorem jumps (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (cen : z none = a) (i : ι) :
    ∃ f : Fin a ↪ Fin k,
      (∀ j, z (some (i,mark s i (f j))) = (j.val : ℤ) + 1) ∧
      (fun t => z (some (i,t))) = (fun t => (Pair.count (fun j => mark s i (f j)) t : ℤ)) := by
  choose g atMark atTime using jump s left right cen i
  have inj : Function.Injective g := by
    intro u v e
    have h := atMark u
    rw [e,atMark] at h
    exact Fin.ext (by omega)
  refine ⟨⟨g,inj⟩,atMark,?_⟩
  funext t
  change z (some (i,t)) = (Pair.count (fun j => mark s i (g j)) t : ℤ)
  have h : 0 ≤ z (some (i,t)) ∧ z (some (i,t)) ≤ a :=
    ⟨(left.1 _).1,(left.2.center i t).trans_eq cen⟩
  exact (pulsed (fun t => z (some (i,t))) t h).symm.trans (by
    simp only [pulse,atTime,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl)

end ThreePlane.Compute.LR.Separation.Saving
