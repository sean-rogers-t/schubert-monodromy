module

public import ThreeGlobal.ExchangeLRSlice
public import ThreeGlobal.ExchangeLRTangentDim

/-! The complementary partitions at a diagonal summand, in zero-based coordinates. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent

structure Inside (a : ι → Fin k → ℕ) (n m : ℕ) : Prop where
  size : n = k+m
  rows : ∀ i, Antitone (a i)
  bound : ∀ i j, a i j ≤ m

def total [Fintype ι] (a : ι → Fin k → ℕ) : ℕ := ∑ i, ∑ j, a i j

variable {p q : Fin k → Fin n} {b : κ → Fin k → ℕ}

def Inside.pos (s : Inside a n m) (i : ι) (j : Fin k) : Fin n :=
  ⟨m + j.val - a i j,by have := s.size; omega⟩

theorem Inside.step (s : Inside a n m) (i : ι) (j : Fin k) :
    prescribedPivots m (a i) j = (s.pos i j).val + 1 := by
  have := s.bound i j
  simp only [prescribedPivots,pos]
  omega

theorem Inside.strict (s : Inside a n m) (i : ι) : StrictMono (s.pos i) := by
  intro x y e
  have lt := prescribedPivots_strictMono (s.rows i) (s.bound i) e
  rw [s.step,s.step] at lt
  omega

theorem Inside.cost (s : Inside a n m) (i : ι) : codim (s.pos i) = ∑ j, a i j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have := s.size
  have := s.bound i j
  simp only [pos]
  omega

theorem Inside.sum [Fintype ι] (s : Inside a n m) :
    ∑ i, codim (s.pos i) = total a := by simp only [s.cost,total]

def label (p : Fin k → Fin n) (j : Fin k) := n-k+j.val-(p j).val
def dualLabel (p : Fin k → Fin n) (j : Fin k) := (p j.rev).val-j.rev.val

def opp (p : Fin k → Fin n) (j : Fin k) : Fin n := (p j.rev).rev

theorem strict_opp (hp : StrictMono p) : StrictMono (opp p) :=
  fun _ _ lt => Fin.rev_lt_rev.mpr (hp (Fin.rev_lt_rev.mpr lt))

theorem opp_opp (p : Fin k → Fin n) : opp (opp p) = p := by
  funext j
  simp [opp]

theorem label_opp (hp : StrictMono p) : label (opp p) = dualLabel p := by
  funext i
  have hn : k ≤ n := by simpa using Fintype.card_le_of_injective _ hp.injective
  have hi := bounds hp i.rev
  simp only [dualLabel,label,opp,Fin.val_rev] at hi ⊢
  omega

theorem label_mono (hp : StrictMono p) : Antitone (label p) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have h := hp (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [label,Fin.val_succ,Fin.val_castSucc]
    omega

theorem label_bound (hp : StrictMono p) (j : Fin k) : label p j ≤ n-k := by
  have := bounds hp j
  unfold label
  omega

theorem label_step (hn : n = k + m) (hp : StrictMono p) (j : Fin k) :
    prescribedPivots m (label p) j = (p j).val+1 := by
  have := bounds hp j
  simp only [prescribedPivots,label]
  omega

theorem dual_area (p : Fin k → Fin n) : ∑ j, dualLabel p j = dim .upper p :=
  Equiv.sum_comp Fin.revPerm (fun j => (p j).val-j.val)

theorem inside_plus (s : Inside a n m) (hp : StrictMono p) :
    Inside (plus (label p) a) n m := by
  refine ⟨s.size,?_,?_⟩
  · rintro (_|i)
    · exact label_mono hp
    exact s.rows i
  rintro (_|i) j
  · exact (label_bound hp j).trans (by have := s.size; omega)
  exact s.bound i j

theorem shape_left [Fintype ι] (s : Inside a n m) (hp : StrictMono p)
    (e : dim .upper p = total a) : Shape (plus (label p) a) n m := by
  have t := inside_plus s hp
  refine ⟨t.size,t.rows,t.bound,?_⟩
  rw [Fintype.sum_option]
  change codim p + total a = _
  have := s.size
  have z := dim_add hp
  rw [show n-k=m by omega] at z
  omega

theorem shape_right [Fintype κ] (s : Inside b n m) (hp : StrictMono p)
    (e : codim p = total b) : Shape (plus (dualLabel p) b) n m := by
  rw [← label_opp hp]
  apply shape_left s (strict_opp hp)
  have h : codim (opp p) = dim .upper p := by
    change (∑ j, label (opp p) j) = _
    rw [label_opp hp,dual_area]
  have := dim_add hp
  have h' := dim_add (strict_opp hp)
  omega

theorem codim_le_of_le (e : q ≤ p) : codim p ≤ codim q :=
  Finset.sum_le_sum fun j _ => Nat.sub_le_sub_left (e j) _

theorem eq_of_codim (hp : StrictMono p) (e : q ≤ p) (h : codim p = codim q) : q = p := by
  funext i
  have h' : ∀ j ∈ (Finset.univ : Finset (Fin k)), label p j ≤ label q j :=
    fun j _ => Nat.sub_le_sub_left (e j) _
  have hh := (Finset.sum_eq_sum_iff_of_le h').mp h i (Finset.mem_univ _)
  have b := (bounds hp i).2
  have c : (q i).val ≤ n-k+i.val := Nat.le_trans (e i) b
  change n-k+i.val-(p i).val = n-k+i.val-(q i).val at hh
  apply Fin.ext
  have t := congrArg (fun a => n-k+i.val-a) hh.symm
  simpa only [Nat.sub_sub_self b,Nat.sub_sub_self c] using t

end ThreePlane.Compute.LR.Slice
