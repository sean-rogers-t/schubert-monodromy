module

public import ThreeGlobal.ExchangeLRSaturateEuler

/-! Compute the extremal height profile and certify the change of solution set. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

def back (r : VectorZ ι n) (i : ι) (j : Fin (n+1)) : ℤ :=
  Fin.reverseInduction (motive := fun _ => ℤ) (r none)
    (fun t x => max (r (some (i,t.castSucc))) (x-1)) j

def close (r : VectorZ ι n) : VectorZ ι n
  | none => r none
  | some (i,j) => back r i j

theorem last (r : VectorZ ι n) (i : ι) : back r i (Fin.last n) = r none :=
  Fin.reverseInduction_last

theorem prev (r : VectorZ ι n) (i : ι) (j : Fin n) :
    back r i j.castSucc = max (r (some (i,j.castSucc))) (back r i j.succ-1) :=
  Fin.reverseInduction_castSucc j

variable [Fintype ι] [CharZero K]

theorem rank_hull (q : Problem K ar r) (P : Fiber ar r) :
    rk (hull ar P.val) = close r := by
  let H := hull ar P.val
  have top : rk H none = r none := congrFun P.property.2 none
  funext v
  rcases v with _ | ⟨i,j⟩
  · exact top
  change rk H (some (i,j)) = back r i j
  induction j using Fin.reverseInduction with
  | last =>
    rw [last]
    have a : rk H (some (i,Fin.last n)) ≤ rk H none := increasing q.free (keep ar P.val) (i,none)
    have b : (n : ℤ) - rk H (some (i,Fin.last n)) ≤ n - rk H none := residual ar P.val (i,none)
    omega
  | cast j ih =>
    rw [prev,← ih]
    have a : r (some (i,j.castSucc)) ≤ rk H (some (i,j.castSucc)) :=
      (P.property.2.symm.le.trans (rk_mono (larger P.property.1))) _
    have b : (j.val : ℤ) - rk H (some (i,j.castSucc)) ≤
        ↑j.succ.val - rk H (some (i,j.succ)) := residual ar P.val (i,some j)
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at b
    have c := (hull_euler q P).2 i j
    change rk H (some (i,j.castSucc)) = r (some (i,j.castSucc)) ∨
        rk H (some (i,j.succ)) = rk H (some (i,j.castSucc))+1 at c
    omega

theorem close_problem (q : Problem K ar r) (P : Fiber ar r) :
    Problem K ar (close r) := by
  refine ⟨q.free,?_⟩
  rw [← rank_hull q P]
  exact (hull_euler q P).1

noncomputable def lift (q : Problem K ar r) (P : Fiber ar r) : Fiber ar (close r) :=
  ⟨hull ar P.val,keep ar P.val,rank_hull q P⟩

variable [IsAlgClosed L]

theorem center_ext (q : Problem K ar r) {P Q : Fiber ar r}
    (e : P.val none = Q.val none) : P = Q := by
  apply (q.separate P Q).mp
  rw [shift,Pi.sub_apply,rk,rk,Pi.inf_apply,e,inf_idem,sub_self]

/-- Each original packet and its saturation have the same center.
Transitivity supplies all preimages, including in nonstandard ranks. -/
noncomputable def equiv (q : Problem K ar r) (P : Fiber ar r) : Fiber ar r ≃ Fiber ar (close r) := by
  refine Equiv.ofBijective (lift q) ⟨fun A B e =>
    center_ext q (congrArg (fun x => x.val none) e),?_⟩
  intro Q
  obtain ⟨g,h⟩ := (close_problem q P).orbit (lift q P) Q
  refine ⟨ThreePlane.Exchange.action K ar r g P,center_ext (close_problem q P) ?_⟩
  rw [← h]
  rfl

end ThreePlane.Compute.LR.Saturate
