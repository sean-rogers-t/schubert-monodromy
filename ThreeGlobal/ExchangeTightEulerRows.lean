module

public import ThreeGlobal.ProfileCentral
public import ThreeGlobal.BlockInputs

/-!
# Rank two on a Schubert arm

A two-plane inside a solution meets the induced complete flag in ranks
which jump at two distinct rows. The pivot rows of the solution suffice,
even when consecutive flag steps in the ambient space are far apart.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local.Tight

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair
open ThreePlane.Cover ThreePlane.Place ThreePlane.Blocks

private theorem jumps (u : Fin 4 → ℕ) (mono : Monotone u)
    (first : u 0 ≤ 1) (last : u 3 = 2)
    (rise : ∀ i : Fin 3, u i.succ ≤ u i.castSucc + 1) :
    ∃ p q : Fin 4, p < q ∧ ∀ r, u r = (if p ≤ r then 1 else 0) +
      (if q ≤ r then 1 else 0) := by
  have find (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2) :
      ∃ p, u p = j ∧ ∀ r, p ≤ r ↔ j ≤ u r := by
    let S := Finset.univ.filter fun r => j ≤ u r
    have mem (r) : r ∈ S ↔ j ≤ u r := by simp [S]
    have ne : S.Nonempty := ⟨3,(mem 3).mpr (hi.trans_eq last.symm)⟩
    let p := S.min' ne
    have hp : j ≤ u p := (mem p).mp (S.min'_mem ne)
    have test (r) : p ≤ r ↔ j ≤ u r :=
      ⟨fun h => hp.trans (mono h),fun h => S.min'_le r ((mem r).mpr h)⟩
    refine ⟨p,le_antisymm ?_ hp,test⟩
    have small (r) (h : r < p) : u r < j := lt_of_not_ge (mt (test r).mpr h.not_ge)
    revert small
    generalize p = b
    intro small
    cases b using Fin.cases with
    | zero => exact first.trans lo
    | succ r =>
      have := small r.castSucc r.castSucc_lt_succ
      exact (rise r).trans (by omega)
  obtain ⟨p,hp,h₁⟩ := find 1 le_rfl (by decide)
  obtain ⟨q,hq,h₂⟩ := find 2 (by decide) le_rfl
  have lt : p < q := lt_of_not_ge (mt (h₂ p).mp (by omega))
  refine ⟨p,q,lt,fun r => ?_⟩
  have bound := mono (show r ≤ 3 by omega)
  simp only [h₁,h₂]
  split_ifs <;> omega

private theorem rise_inf {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (U : Submodule E V) {A B : Submodule E V} (inc : A ≤ B)
    (one : finrank E B = finrank E A + 1) :
    finrank E ↥(U ⊓ B) ≤ finrank E ↥(U ⊓ A) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ B) A
  rw [inf_assoc,inf_eq_right.mpr inc] at h
  have := Submodule.finrank_mono (show (U ⊓ B) ⊔ A ≤ B from sup_le inf_le_right inc)
  omega

variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
    {n m k : ℕ} {a : ι → Fin k → ℕ}

theorem diagonal (s : Shape a n m) (P : ↥(solutions (geometricCell K ι n) a m)) :
    asInt (expandMarks s (profile P P)) = ranks (heights s) k := by
  have arm (i j) : (profile P P).2 i j = j.val + 1 := by
    change finrank _ ↥((P.val ⊓ P.val) ⊓ steps _ _ _ i j) = _
    rw [inf_idem,exact_generic s P]
  funext v
  rcases v with _|⟨i,t⟩
  · change ((profile P P).1 : ℤ) = k
    rw [(first_eq_iff P P).mpr rfl]
  simp only [asInt,expandMarks,ranks,armRank,heights]
  split
  · omega
  rw [arm]
  dsimp only
  omega

theorem euler_bounds (s : Shape a n m) (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    let Z := asInt (expandMarks s (profile P Q))
    euler Z (exterior (heights s) k Z) ≤ 0 ∧
    0 ≤ euler Z (dims ι n - ranks (heights s) k) := by
  obtain ⟨L,_,_,F,hc,hi,har,hl⟩ := common_frame K s
  have self := diagonal_bound s (F P Q) (hi P Q)
  have mixed := mixed_bound (F P Q) (F P P) (hi P Q) (har P Q P P) (hl P Q P)
  rw [hc] at self
  rw [hc,hc,diagonal,exterior,sub_add_cancel] at mixed
  exact ⟨self,mixed⟩

theorem two_rows {a : ι → Fin 4 → ℕ} (s : Shape a n m)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) (rank : (profile P Q).1 = 2) (i : ι) :
    ∃ p q : Fin 4, p < q ∧ ∀ r, (profile P Q).2 i r =
      (if p ≤ r then 1 else 0) + (if q ≤ r then 1 else 0) := by
  let F := steps (geometricCell K ι n) a m i
  have inc : Monotone F := steps_mono _ _ s.rows s.bound i
  apply jumps
  · intro x y le
    exact Submodule.finrank_mono (inf_le_inf_left (P.val ⊓ Q.val) (inc le))
  · exact (Submodule.finrank_mono
      (show (P.val ⊓ Q.val) ⊓ F 0 ≤ P.val ⊓ F 0 from inf_le_inf_right _ inf_le_left)).trans_eq
        (exact_generic s P i 0)
  · have top : P.val ⊓ F 3 = P.val := Submodule.eq_of_le_of_finrank_eq inf_le_left
      ((exact_generic s P i 3).trans P.property.1.symm)
    change finrank _ ↥((P.val ⊓ Q.val) ⊓ F 3) = 2
    rw [inf_eq_left.mpr (inf_le_left.trans (inf_eq_left.mp top))]
    exact rank
  intro j
  have h := rise_inf Q.val (inf_le_inf_left P.val (inc j.castSucc_lt_succ.le))
    ((exact_generic s P i j.succ).trans (congrArg (· + 1) (exact_generic s P i j.castSucc).symm))
  rw [← inf_assoc,← inf_assoc,inf_comm Q.val P.val] at h
  exact h

end ThreePlane.Exchange.Wreath.Local.Tight
