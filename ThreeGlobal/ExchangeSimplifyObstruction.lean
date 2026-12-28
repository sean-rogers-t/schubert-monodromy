module

public import ThreeGlobal.ExchangeSimplifyBalance
public import ThreeGlobal.ExchangeClassifier

/-!
# A partition obstruction from several labels at once

If the same row choices have total length strictly larger than the width,
a solution would give a nonzero vector common to steps of total codimension
strictly larger than the ambient projective dimension. Enlarge the steps
until equality. The line in the enlarged steps meets no earlier step.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame ThreePlane.Compute ThreePlane.Duality Module Submodule Realize

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] {n k m : ℕ}
  {p : ι → Fin (n+1)} {a : ι → Fin (k+1) → ℕ} {r : ι → Fin (k+1)}

private theorem enlarge_aux {e : ℕ} (sum : ∑ i, (n - (p i).val) = n + e) :
    ∃ p' : ι → Fin (n+1), p ≤ p' ∧ Total p' := by
  classical
  induction e generalizing p with
  | zero => exact ⟨p,le_rfl,sum⟩
  | succ e ih =>
    have ex : ∃ i, (p i).val < n := by
      by_contra! fail
      have z : ∑ i, (n - (p i).val) = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (fail i)
      omega
    obtain ⟨i,lt⟩ := ex
    let p' (j : ι) : Fin (n+1) := if j = i then ⟨(p i).val+1,by omega⟩ else p j
    have le : p ≤ p' := by
      intro j
      by_cases eq : j = i
      · subst j
        exact Fin.le_def.mpr (by simp [p'])
      simp [p',eq]
    have eq (j : ι) : n - (p j).val = n - (p' j).val + if j = i then 1 else 0 := by
      by_cases h : j = i
      · subst j
        simp [p']; omega
      simp [p',h]
    rw [Finset.sum_congr rfl (fun j _ => eq j),Finset.sum_add_distrib] at sum
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sum
    obtain ⟨q,pq,hq⟩ := ih (p := p') (by omega)
    exact ⟨q,le.trans pq,hq⟩

theorem enlarge (over : n < ∑ i, (n - (p i).val)) :
    ∃ p' : ι → Fin (n+1), p ≤ p' ∧ Total p' ∧ ∃ i, p i < p' i := by
  obtain ⟨p',le,tot⟩ := enlarge_aux (p := p)
    (e := (∑ i, (n - (p i).val))-n) (by omega)
  refine ⟨p',le,tot,?_⟩
  by_contra! bad
  have eq : p = p' := le_antisymm le bad
  exact (not_lt_of_ge (show ∑ i, (n - (p i).val) ≤ n from (eq.symm ▸ tot : Total p).le)) over

theorem no_common [IsAlgClosed L] {x : Short L ι (n+1) (n+1)}
    {g : ι → Frame L (Fin (n+1))} (gx : Presents x g) (free : AlgebraicIndependent K x)
    (over : n < ∑ i, (n - (p i).val)) {w : Fin (n+1) → L} (mem : InSteps g p w) : w = 0 := by
  obtain ⟨p',le,tot,i,lt⟩ := enlarge over
  obtain ⟨D⟩ := direction gx free tot
  have small : AlgebraicIndependent K D.reduced := (D.free free tot).comp _ Sum.inl_injective
  obtain ⟨c⟩ := square_exists small
  have hq := D.quotient gx c.flags free tot
  have mem' : InSteps g p' w := fun j => flag_mono _ (Nat.succ_le_succ (le j)) (mem j)
  have ker := LinearMap.mem_ker.mpr (hq.common w mem')
  have d := dim_map (project D.v) (flag (g i) ((p i).val+1))
  rw [hq.initial i _ lt,flag_dim,flag_dim] at d
  have zero : flag (g i) ((p i).val+1) ⊓ (project D.v).ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    omega
  exact (Submodule.mem_bot L).mp (zero ▸ (show w ∈ flag (g i) ((p i).val+1) ⊓
    (project D.v).ker from ⟨mem i,ker⟩))

theorem obstructed (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (s : Shape a (n+1) m) (budget : ∑ i, (k - (r i).val) = k)
    (over : m < ∑ i, a i (r i)) : genericDegree K (n+1) m a = 0 := by
  obtain ⟨L,_,_,_,x,free⟩ := independent_constants K (Entry ι (Fin (n+1)) (n+1))
  obtain ⟨g,u,big⟩ := array_action s free
  have gx : Presents x g := big.flags
  have total : n < ∑ i, (n - (marks s r i).val) := by
    have size := s.size
    have term (i) : n - (marks s r i).val = (k - (r i).val) + a i (r i) := by
      have := s.bound i (r i)
      dsimp only [marks]
      omega
    rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib,budget]
    omega
  refine Nat.card_eq_zero.mpr (.inl ⟨fun P => ?_⟩)
  let H := (u P).val
  have sol : Solution g a m H := (u P).property
  let A := fun i => steps g a m i (r i)
  have lower := Pieri.common_bound H A (fun i => k - (r i).val) Finset.univ (fun i _ => by
    have d := sol.2 i (r i)
    dsimp only [A]
    rw [sol.1]
    omega)
  have zero : Finset.univ.inf A = ⊥ := by
    apply bot_unique
    intro w hw
    apply (Submodule.mem_bot L).mpr
    apply no_common gx free total
    intro i
    rw [← marked_step]
    exact (show Finset.univ.inf A ≤ A i from Finset.inf_le (Finset.mem_univ i)) hw
  rw [budget,sol.1,zero,inf_bot_eq,finrank_bot] at lower
  omega

theorem classify_obstructed {l : List (List ℕ)} (v : ValidInput (k+1) m l)
    {R : Fin l.length → Fin (k+1)} (budget : ∑ i, (k - (R i).val) = k)
    (over : m < ∑ i, rows (k+1) l i (R i)) : Compute.classify (k+1) m l = .zero := by
  let C := AlgebraicClosure ℚ
  apply (classify_zero C ..).mpr
  refine ⟨v,?_⟩
  have s := ((validInput_iff ..).mp v).2
  rw [show k+1+m = k+m+1 by omega] at s ⊢
  exact obstructed C s budget over

end ThreePlane.Exchange.Simplify.Common
