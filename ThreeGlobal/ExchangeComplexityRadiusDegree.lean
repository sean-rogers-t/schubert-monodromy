module

public import ThreeGlobal.ExchangeComplexityRadius
public import Mathlib.Data.Nat.Log

/-!
# Using the actual degree to control the visited ranks

Each unit of subset size costs a factor of at least two in the degree
of a full tower. Individual ratios in the reduction need not be that
large. First count the units in the complete tower and then use the
distance bound on a path of at most that many steps.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality DP Wreath Saturate

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m d D : ℕ}
    {ar : ι → Arrows n L} {r : VectorZ ι n} {xs : List (ℕ × ℕ)}

namespace Radius

private theorem central (j : ℕ) : 2^j ≤ (2*j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show 2*(j+1) = 2*j+1+1 by omega,Nat.choose_succ_succ',
      Nat.choose_symm_half,← Nat.mul_two]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.choose_le_succ ..))

theorem power_le (h : ∀ p ∈ xs, 2*p.2 ≤ p.1) :
    2^offDiagonal xs ≤ towerDegree xs := by
  induction xs with
  | nil => simp [offDiagonal,towerDegree]
  | cons p l ih =>
    have wide := h p List.mem_cons_self
    have tail := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    change 2^(p.2 + offDiagonal l) ≤ p.1.choose p.2 * towerDegree l
    rw [pow_add]
    exact Nat.mul_le_mul ((central p.2).trans (Nat.choose_le_choose _ wide)) tail

section
variable [Fintype ι] [Encodable ι] [DecidableEq ι] [CharZero K] [IsAlgClosed L]
    [IsAlgClosed K]

/-- A positive instance has one search per off-diagonal orbit, truncated
at the shortcut for the last available unit of fuel. -/
theorem count (e : Fin d ≃ ι) (fuel : ℕ) (q : Problem K ar r)
    (g : Tower (ThreePlane.Exchange.action K ar r) xs)
    (D : ℕ) (hD : D = Nat.card (Fiber ar r)) :
    (visits e fuel r D).length = min (fuel-1) (offDiagonal xs) := by
  induction fuel generalizing r xs D with
  | zero => simp [visits]
  | succ u ih =>
    rw [visits,memo_get]
    have pos := Nat.card_pos_iff.mpr ⟨g.full.nonempty,q.finite⟩
    split
    next few =>
      obtain ⟨small,⟨P⟩⟩ := Nat.card_eq_one_iff_unique.mp
        (show Nat.card (Fiber ar r) = 1 by omega)
      have z := g.unique (.point ⟨P,fun _ => small.elim _ _⟩)
      simp [z,offDiagonal]
    next many =>
      split
      next last => simp [last]
      next ne =>
        obtain ⟨P⟩ := g.full.nonempty
        have c := Nat.card_congr (equiv q P)
        have cc := close_problem q P
        have gg := g.transfer (Pure.saturate_action q P)
        have : Nontrivial (Fiber ar (close r)) := by
          rcases subsingleton_or_nontrivial (Fiber ar (close r)) with s|t
          · exact (many ((hD.trans c).trans (Nat.card_eq_one_iff_unique.mpr
              ⟨s,⟨lift q P⟩⟩)).le).elim
          exact t
        obtain ⟨p,more,_,lo,_,adj,_,lift'⟩ := reduce_step cc
        let ys := (Algorithm.classify (Algorithm.reduce (close r)).1).2
        have old : Tower (ThreePlane.Exchange.action K ar (Algorithm.reduce (close r)).1) ys :=
          (classify_packet p).2 (more.trans_eq (classify_packet p).1.symm)
        obtain ⟨hd,t⟩ := lift' _ old
        have red : reduce e (close r) D = Algorithm.reduce (close r) := by
          rw [reduce_eq,Repeat.step_correct (limited_correct e) e q P,
              hD,c,← degree_eq cc,Engine.reduce_eq Pure.jacobian_correct e cc]
        dsimp only
        rw [List.length_cons,red,hD,c,adj,Nat.mul_div_cancel _ (Nat.succ_pos _),
          ih p old _ rfl,gg.unique t,restore_length lo hd]
        omega

end

end Radius

/-- A bound that uses only the original box, number of flags and degree. -/
def degreeHeight (k m d D : ℕ) :=
  let i := min (depth k m d - 2) (Nat.log 2 D - 1)
  Radius.envelope k (orbitGap d) i

theorem degreeHeight_le (k m d D : ℕ) : degreeHeight k m d D ≤ localHeight k m d :=
  Radius.envelope_mono_i (min_le_left ..) (by unfold orbitGap depth; split <;> omega)

theorem degreeHeight_linear (k m d : ℕ) (many : 1 < D) :
    degreeHeight k m d D ≤ D/2*k := by
  let i := min (depth k m d - 2) (Nat.log 2 D - 1)
  have r : orbitGap d ≤ k ∨ i = 0 := by
    unfold i orbitGap depth
    split <;> omega
  have pos : 1 ≤ Nat.log 2 D :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by rw [pow_one]; omega)
  apply (Radius.envelope_old _ _ _ r).trans
  apply Nat.mul_le_mul_right
  rw [Nat.le_div_iff_mul_le (by decide),← pow_succ]
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (by unfold i; omega)

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {p : ι → Fin k → ℕ}

theorem trace_degree (s : Shape p n m) (e : Fin d ≃ ι) :
    let D := Product.degree (Product.ofShape s e)
    (trace s e).length ≤ min (depth k m d - 1) (Nat.log 2 D) ∧
      ∀ x ∈ trace s e, (x none).toNat ≤ min (degreeHeight k m d D) (D/2*k) := by
  dsimp only
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  let r := ranks (heights s) k
  have q : Problem C ar r := ⟨hi,euler_shape s⟩
  let D := Product.degree (Product.ofShape s e)
  have de : D = Nat.card (Fiber ar r) :=
    (Product.generic_degree ℚ s e).symm.trans ((packet_degree ℚ s).symm.trans (degree_eq q))
  by_cases many : D ≤ 1
  · have empty : trace s e = [] := by
      unfold trace
      cases depth k m (Fintype.card ι) <;> simp [visits,show Product.degree (Product.ofShape s e) ≤ 1 from many]
    simp [empty]
  have pos : 0 < Nat.card (Fiber ar r) := by omega
  have tower := (classify_packet q).2 (pos.trans_eq (classify_packet q).1.symm)
  have num := Radius.power_le fun a ha => (tower.parameters a ha).2
  rw [← tower.degree,← de] at num
  have level := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (show D ≠ 0 by omega)).mpr num
  have eq : Fintype.card ι = d := by rw [← Fintype.card_congr e,Fintype.card_fin]
  constructor
  · apply le_min (trace_length s e)
    exact (Radius.count e (depth k m (Fintype.card ι)) q tower _ de).trans_le
      ((min_le_right _ _).trans level)
  intro x hx
  obtain ⟨i,fi,li,_,bi⟩ := Radius.path e (depth k m (Fintype.card ι)) q tower _ de x hx
  rw [eq] at fi bi
  rw [show (r none).toNat = k by exact Int.toNat_natCast k] at bi
  have hb : (x none).toNat ≤ Radius.envelope k (orbitGap d) i := by
    unfold Radius.envelope
    omega
  have h : (x none).toNat ≤ degreeHeight k m d D := by
    refine hb.trans (Radius.envelope_mono_i (by omega) ?_)
    exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (by
      unfold orbitGap depth
      split <;> omega)
  exact le_min h (h.trans (degreeHeight_linear _ _ _ (by omega)))

end ThreePlane.Compute.LR.Fast
