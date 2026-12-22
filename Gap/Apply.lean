module

public import Schubert.BKPTheorem

/-!
# Passing the one-extra-box bound to the one-input pencils

The comparison of two codimensions singles out the partition (x-1,y).
Its missing boxes have the required prefix bounds once the first-row
threshold is crossed. Below this threshold the ordinary degree difference
is at most one. Full strips and a permutation recover arbitrary inputs.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP.Gap
open Presentation
open scoped Classical

/-- The combinatorial estimate needed for a sorted list of strips. -/
def Core : Prop :=
  ∀ {k m s : ℕ} (x : Shape k m) (c : Fin s → ℕ), Monotone c →
    (∑ i, x.val i) + (∑ j, c j) + 1 = k*m →
    (∀ t : ℕ, 0 < t → load (Room.gap x) (k-t) ≤ load c (s-t)) →
    (H 1 * product c : Mat k m) x (rect k m) - excess c x (rect k m) ≤ 1

variable {k m s x y : ℕ}

/-- The four quantities have the same tail. The signed difference of
ordinary degrees includes the case of a strip wider than the rectangle. -/
def Estimate (k m x y : ℕ) (c : Fin s → ℕ) : Prop :=
  (number k m (two x y c) : ℤ) - number k m (two (x+1) (y-1) c) ≤
    1 + BGen.g k m (two (x-1) y c) - BGen.g k m (two x (y-1) c)

/-- The strict first-row threshold gives the only prefix inequality
that does not follow directly from the area and the width bounds. -/
theorem pair_prefix (hk : 2 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i, c i) = k*m) (hs : k ≤ s)
    (big : m-x < load c (s+1-k)) :
    let w := pair hk (show y ≤ x-1 by omega) (show x-1 < m by omega)
    (∑ i, w.val i) + (∑ i, c i) + 1 = k*m ∧
    ∀ t : ℕ, 0 < t → load (Room.gap w) (k-t) ≤ load c (s-t) := by
  -- A zero-length opening lets us use the established gap formulas.
  let z : Opening.Move k m (x-1) y 0 (x-1) y 0 :=
    ⟨hk,by omega,le_rfl,le_rfl,by omega,Nat.zero_le _,fun _ => rfl,rfl⟩
  intro w
  have hw : w = z.toShape := by
    apply Subtype.ext
    funext i
    simp [w,pair,twoRows,Opening.Move.toShape]
  rw [hw,z.sum]
  refine ⟨by omega,fun t ht => ?_⟩
  by_cases empty : k ≤ t
  · rw [Nat.sub_eq_zero_of_le empty,Room.load_zero]
    exact Nat.zero_le _
  by_cases first : k-t = 1
  · rw [first,(Opening.load_init z).1,show s-t = s+1-k by omega]
    omega
  have sum := Room.gap_total z.toShape
  rw [z.sum] at sum
  have last := Opening.load_many z t (by omega) (.inr rfl)
  have bound := Opening.left_bound c cap t (by omega)
  omega

/-- The unmarked box in the first row contributes the entire shifted
degree difference. All the other first boxes cancel against the gain. -/
private theorem estimate_large (core : Core) (hk : 2 ≤ k) (hy : 0 < y)
    (lt : y < x) (hx : x ≤ m) (c : Fin s → ℕ) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i, c i) = k*m) (hc : Monotone c) (hs : k ≤ s)
    (big : m-x < load c (s+1-k)) : Estimate k m x y c := by
  have xy : y ≤ x-1 := by omega
  have xm : x-1 < m := by omega
  obtain ⟨area,limits⟩ := pair_prefix hk hy lt hx c cap tot hs big
  have b := core (pair hk xy xm) c hc area limits
  have u := diff_apply (M:=product c) (y:=rect k m) (U_pair hk xy xm)
  have g := transfer hk hy xy xm c
  rw [Nat.sub_add_cancel (by omega),gain_end] at g
  rw [Estimate,raised_entry hk hy lt hx c]
  omega

private theorem estimate_tiny (hk : 0 < k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i,c i) = k*m)
    (thin : k = 1 ∨ s < k ∨ (k = 2 ∧ x = m)) : Estimate k m x y c := by
  let a := two x y c
  have hm : 0 < m := by omega
  have p : ∀ i, 0 < a i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a,two] using (hy.trans lt)
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [a,two] using hy
      | succ i => simpa [a,two] using pos i
  have q : ∀ i, a i ≤ m := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a,two] using hx
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [a,two] using (lt.le.trans hx)
      | succ i => simpa [a,two] using (cap i).le
  have t : ∑ i, a i = k*m := by
    simp only [a,two,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    omega
  have small : s+2 ≤ k+1 ∨
      k ≤ (Finset.univ.filter fun i => a i = m).card + 1 := by
    rcases thin with h|h|⟨h,e⟩
    · omega
    · omega
    have step : 0 < (Finset.univ.filter fun i => a i = m).card :=
      Finset.card_pos.mpr ⟨0,by simp [a,two,e]⟩
    omega
  have data (i) : number k m a = 1 ∧ BGen.g k m (BCut.reduced a i) = 0 := by
    obtain ⟨d,γ,B,eval,_,_,_,one,zero,test,_⟩ := Special.one_input_evaluate k m _ a hk hm p q t i
    have hd := one.mp (test.mpr small)
    rw [BEval.evaluate_eq,zero hd,hd] at eval
    exact ⟨(Prod.mk.inj eval).1,(Prod.mk.inj (Prod.mk.inj eval).2).1.trans Nat.cast_zero⟩
  have fst : BCut.reduced a 0 = two (x-1) y c := by
    funext l
    cases l using Fin.cases <;> simp [BCut.reduced,a,two]
  have snd : BCut.reduced a (Fin.succ 0) = two x (y-1) c := by
    funext l
    cases l using Fin.cases with
    | zero => simp [BCut.reduced,a,two]
    | succ l =>
      cases l using Fin.cases <;>
        simp only [BCut.reduced,a,two,Fin.succ_inj,Fin.cons_succ,Fin.cons_zero] <;> simp
  rw [Estimate,← fst,← snd,(data 0).2,(data _).2,(data 0).1]
  omega

private theorem estimate_sorted (core : Core) (hk : 0 < k) (hy : 0 < y)
    (lt : y < x) (hx : x ≤ m) (c : Fin s → ℕ) (pos : ∀ i, 0 < c i)
    (cap : ∀ i, c i < m) (tot : x+y+(∑ i, c i) = k*m) (hc : Monotone c) :
    Estimate k m x y c := by
  by_cases thin : k = 1 ∨ s < k ∨ (k = 2 ∧ x = m)
  · exact estimate_tiny hk hy lt hx c pos cap tot thin
  have k2 : 2 ≤ k := by omega
  by_cases big : m-x < load c (s+1-k)
  · exact estimate_large core k2 hy lt hx c cap tot hc (by omega) big
  have one := tight_unique k2 hy lt hx c (le_of_not_gt big)
  have xy : y ≤ x-1 := by omega
  have xm : x-1 < m := by omega
  have g := transfer k2 hy xy xm c
  rw [Nat.sub_add_cancel (by omega)] at g
  have nn := gain_nonneg c (pair k2 xy xm) (rect k m)
  rw [Estimate,raised_entry k2 hy lt hx c]
  omega

private theorem tail_perm (x y : ℕ) {b c : Fin s → ℕ}
    (h : (List.ofFn b).Perm (List.ofFn c)) :
    (List.ofFn (two x y b)).Perm (List.ofFn (two x y c)) := by
  simp only [two,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero]
  exact (h.cons y).cons x

private theorem rotate (m x y : ℕ) (c : Fin s → ℕ) :
    (List.ofFn (two x y (Fin.cons (α:=fun _ => ℕ) m c))).Perm
      (List.ofFn (Fin.cons (α:=fun _ => ℕ) m (two x y c))) := by
  simp only [two,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero]
  exact ((List.Perm.swap m y (List.ofFn c)).cons x).trans (List.Perm.swap m x _)

/-- The estimate is invariant under any permutation of the common tail. -/
private theorem estimate_perm (k m x y : ℕ) [NeZero k] {b c : Fin s → ℕ}
    (h : (List.ofFn b).Perm (List.ofFn c)) :
    Estimate k m x y b ↔ Estimate k m x y c := by
  have eq (p q : ℕ) := Reduce.perm k m (tail_perm p q h)
  unfold Estimate
  rw [(eq x (y-1)).1,(eq (x-1) y).1,(eq (x+1) (y-1)).2,(eq x y).2]

/-- A maximal stationary condition removes a row in all four terms. -/
private theorem estimate_drop (k m x y : ℕ) [NeZero k] (c : Fin s → ℕ) :
    Estimate (k+1) m x y (Fin.cons (α:=fun _ => ℕ) m c) ↔ Estimate k m x y c := by
  have eq (p q : ℕ) := Reduce.perm (k+1) m (rotate m p q c)
  unfold Estimate
  rw [(eq x (y-1)).1,(eq (x-1) y).1,(eq (x+1) (y-1)).2,(eq x y).2,
    genus_drop,genus_drop,number_drop,number_drop]

/-- It suffices to prove the estimate for a sorted tail containing
only conditions strictly smaller than the width. -/
private theorem estimate_reduce
    (core : Core) (hk : 0 < k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i ≤ m)
    (tot : x+y+(∑ i, c i) = k*m) : Estimate k m x y c := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases strict : ∀ i, c i < m
    · apply (estimate_perm _ _ _ _ ((Tuple.sort c).ofFn_comp_perm c)).mp
      refine estimate_sorted core hk hy lt hx _ (fun i => pos _) (fun i => strict _) ?_
        (Tuple.monotone_sort c)
      simpa only [Function.comp_apply,Equiv.sum_comp] using tot
    push Not at strict
    obtain ⟨j,hj⟩ := strict
    cases s with
    | zero => exact j.elim0
    | succ s =>
      let e := Equiv.swap 0 j
      let d := fun i : Fin s => c (e i.succ)
      have front : c (e 0) = m := by simpa [e] using le_antisymm (cap j) hj
      have rem : x+y+(∑ i, d i) = k*m := by
        have sum := Equiv.sum_comp e c
        rw [Fin.sum_univ_succ,front] at sum
        rw [Nat.succ_mul] at tot
        unfold d
        omega
      have smaller : 0 < k := by
        by_contra! h
        rw [show k = 0 by omega,zero_mul] at rem
        omega
      let := (⟨smaller.ne'⟩ : NeZero k)
      have eq : c ∘ e = Fin.cons (α:=fun _ => ℕ) m d := by
        funext i
        cases i using Fin.cases <;> simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,
          front,d]
      apply (estimate_perm _ _ _ _ (e.ofFn_comp_perm c)).mp
      rw [eq,estimate_drop]
      exact ih smaller d (fun _ => pos _) (fun _ => cap _) rem

/-- Adjacent degree loss is at most one more than the genus gain.
This version applies to any two unequal slots in their original positions. -/
theorem gap_of_bound (core : Core) (hk : 0 < k) (a : Fin s → ℕ)
    (pos : ∀ l, 0 < a l) (cap : ∀ l, a l ≤ m) (total : ∑ l, a l = k*m)
    (i j : Fin s) (lt : a j < a i) :
    (number k m a : ℤ) - number k m (shifted a i j) ≤
      1 + BGen.g k m (BCut.reduced a i) - BGen.g k m (BCut.reduced a j) := by
  let := (⟨hk.ne'⟩ : NeZero k)
  have ne : i ≠ j := fun eq => lt.ne (congrArg a eq.symm)
  match s with
  | 0 => exact i.elim0
  | 1 => exact (ne (Subsingleton.elim _ _)).elim
  | n+2 =>
    obtain ⟨e,hi,hj⟩ := PenMotion.pair_perm
      (show (0 : Fin (n+2)) ≠ (0 : Fin (n+1)).succ by simp) ne
    let tail (b : Fin (n+2) → ℕ) (l : Fin n) := b (e l.succ.succ)
    have perm (b : Fin (n+2) → ℕ) : b ∘ e = two (b i) (b j) (tail b) := by
      funext l
      cases l using Fin.cases with
      | zero => simp [two,hi]
      | succ l =>
        cases l using Fin.cases with
        | zero => simp only [Function.comp_apply,two,hj,Fin.cons_succ,Fin.cons_zero]
        | succ l => simp [two,tail]
    have eq (b : Fin (n+2) → ℕ) :
        BGen.g k m b = BGen.g k m (two (b i) (b j) (tail b)) ∧
        number k m b = number k m (two (b i) (b j) (tail b)) := by
      have h := (e.ofFn_comp_perm b).symm
      rw [perm b] at h
      exact Reduce.perm k m h
    have ni (l : Fin n) : e l.succ.succ ≠ i := hi ▸ e.injective.ne (by simp)
    have nj (l : Fin n) : e l.succ.succ ≠ j := hj ▸ e.injective.ne
      (fun h => Fin.succ_ne_zero l (Fin.succ_inj.mp h))
    have ti : tail (BCut.reduced a i) = tail a := by
      funext l
      simp [tail,BCut.reduced,ni]
    have tj : tail (BCut.reduced a j) = tail a := by
      funext l
      simp [tail,BCut.reduced,nj]
    have ts : tail (shifted a i j) = tail a := by
      funext l
      simp [tail,shifted,ni,nj]
    have sum : a i + a j + (∑ l, tail a l) = k*m := by
      have eq := (Equiv.sum_comp e a).trans total
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,hi,hj] at eq
      rw [add_assoc]
      exact eq
    have test := estimate_reduce core hk (pos j) lt (cap i) (tail a)
      (fun l => pos _) (fun l => cap _) sum
    rw [(eq (BCut.reduced a j)).1,(eq (BCut.reduced a i)).1,(eq (shifted a i j)).2,
      (eq a).2,tj,ti,ts]
    simpa only [Estimate,BCut.reduced,shifted,ne,ne.symm,ite_false,ite_true] using test

end Schubert.KP.Gap

namespace Schubert.Special
open Presentation KP BGen

/-- All moving slots retain the generality of the one-input theorem.
For unequal sizes, the loss of ordinary degree bounds the genus gain
and half of the branch count gain, up to an additive one. -/
theorem one_input_gap_of_bound (core : KP.Gap.Core) (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    let d := number k m a
    ∃ γ B : Fin s → ℕ,
      (∀ i, (γ i : ℤ) = g k m (BCut.reduced a i) ∧ (B i : ℤ) = 2 * half k m a i ∧
        BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d (γ i) (B i)) ∧
      ∀ i j, a j < a i →
        let δ := (d : ℤ) - number k m (shifted a i j)
        γ j ≤ γ i ∧ B j ≤ B i ∧
        (B i : ℤ) - B j = 2 * ((γ i : ℤ) - γ j) ∧
        δ ≤ 1 + (γ i : ℤ) - γ j ∧
        2 * (δ - 1) ≤ (B i : ℤ) - B j ∧
        (B j < B i ↔ 2 ≤ δ) := by
  intro d
  obtain ⟨γ,B,h,order⟩ := one_input_order k m s a hk hm pos cap total
  refine ⟨γ,B,h,fun i j lt => ?_⟩
  obtain ⟨u,v,e,_,strict⟩ := order i j lt.le
  have test := strict lt
  have bound := KP.Gap.gap_of_bound core hk a pos cap total i j lt
  rw [← (h i).1,← (h j).1] at bound
  dsimp only [d]
  omega

end Schubert.Special
