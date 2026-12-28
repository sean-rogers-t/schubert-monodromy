module

public import ThreeGlobal.ExchangeLRDPSelect

/-! Completeness and recovery of the extremal rank profile from a single retained witness. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
namespace Task

variable [Fintype ι] [DecidableEq ι] {d : ℕ} {T : Task ι n} {c : ℤ}
    {e : Fin d ≃ ι} {z : VectorZ ι n}

def measure (T : Task ι n) (z : VectorZ ι n) := ∑ i, profit T.high (read z i)

omit [DecidableEq ι] in
theorem from_value {S : T.Point c} (h : Reach (T.offered c) (labels e) S) :
    T.measure (T.emit c S) = S.value := by
  have eq (i) : profit T.high (S.use i).arm = (S.use i).value :=
    congrArg Ticket.value (from_menu h i).1
  change (∑ i, profit T.high (S.use i).arm) = _
  simp only [eq,h.value,sum_labels]

theorem select_best (h : T.Feasible e z) (avail : ∀ i, read z i ∈ T.choices (z none) i) :
    ∃ y, T.select e (z none) = some y ∧ T.measure z ≤ T.measure y := by
  have p : T.Feasible e (paste (z none) (read z)) := by rw [paste_read]; exact h
  rw [Feasible,zero_iff _ _ e,Spec.product_iff,Spec.product_iff] at p
  obtain ⟨score,⟨le,ls,x,hx⟩,re,rs,y,hy⟩ := p
  let S : T.Point (z none) :=
    ⟨fun i => T.ticket (z none) i (read z i),x,y,T.total (z none),T.measure z⟩
  have g : Reach (T.offered (z none)) (labels e) S := by
    refine ⟨fun i _ => ?_,hx,hy,score.symm,?_⟩
    · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨avail i,decide_eq_true ⟨ls i,rs i⟩⟩,rfl⟩
    exact (sum_labels e (fun i => profit T.high (read z i))).symm
  obtain ⟨Q,hQ,v⟩ := pick_best g (show S.score = T.total (z none) from rfl)
  refine ⟨T.emit _ Q,?_,v.trans_eq (from_value (pick_ok (nodup_labels e) hQ).1).symm⟩
  rw [select,ite_eq_left (And.intro le re),hQ]
  rfl

open Joint.Fast

omit [DecidableEq ι] in
theorem separates {y : VectorZ ι n} (ec : y none = z none)
    (vl : T.measure z ≤ T.measure y) (le : ∀ v, sign T.high (y v) ≤ sign T.high (z v)) :
    y = z := by
  have left (i) : profit T.high (read y i) ≤ profit T.high (read z i) :=
    Finset.sum_le_sum (fun _ _ => le _)
  have e : T.measure y = T.measure z := le_antisymm (Finset.sum_le_sum (fun i _ => left i)) vl
  funext v
  rcases v with _|⟨i,j⟩
  · exact ec
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun t _ => left t)).mp e i
    (Finset.mem_univ _)
  have a := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun u => sign T.high (read y i u)) (g := fun u => sign T.high (read z i u))
    (fun u _ => le _)).mp h j (Finset.mem_univ _)
  exact (sign_sign T.high _).symm.trans ((congrArg (sign T.high) a).trans (sign_sign T.high _))

end Task

end ThreePlane.Compute.LR.DP
