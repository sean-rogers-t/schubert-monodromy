module

public import ThreeGlobal.ExchangeComplexityTicket

/-!
# Exact selection after both compressions

Each transition function is constructed outside the fold, allowing a
kernel to share a prepared table throughout a trial.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP
open Score (Safe readback score_floor)

variable {ι : Type} {n k m s t d : ℕ} {T : DP.Task ι n} {e : Fin d ≃ ι}
    {c : ℤ} {z : VectorZ ι n} [DecidableEq ι]

def best (kernel : Kernel) (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  let first := kernel.step (Thunk.mk fun _ => Product.index k m)
  let second := kernel.step (Thunk.mk fun _ => Product.index s t)
  let v := l.foldr (fun i states =>
    Score.compact Score.code Score.objective ((pack menu i).flatMap fun a =>
      states.flatMap (Fast.cross first.query second.query i (Fast.item a)))) [initial ι n k m s t]
  (v.filter (fun z => z.score = d)).argmax State.value

theorem best_eq (kernel : Kernel) (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :
    best kernel menu l d = Score.pick (pack menu) l d := by
  simp only [best,kernel.step_eq,Fast.cross_eq,Fast.item_eq]
  rfl

def select (kernel : Kernel) (T : DP.Task ι n) (e : Fin d ≃ ι) (c : ℤ) : Option (VectorZ ι n) :=
  if T.first.center c ∧ T.second.center c then
    (best kernel (T.offered c) (DP.labels e) (T.total c)).map (T.emit c)
  else none

variable [Fintype ι] {kernel : Kernel}

theorem select_ok (h : select kernel T e c = some z) : z none = c ∧ T.Feasible e z := by
  rw [select,best_eq] at h
  split at h
  next hc =>
    obtain ⟨S,hS,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,hs⟩ := pick_ok (nodup_labels e) hS
    obtain ⟨left,right,eq⟩ := readback hc p
    exact ⟨rfl,by rw [eq,hs,neg_add_cancel],left,right⟩
  contradiction

theorem select_best (safe : Safe T e) (h : T.Feasible e z) (avail : ∀ i, DP.read z i ∈ T.choices (z none) i) :
    ∃ y, select kernel T e (z none) = some y ∧ T.measure z ≤ T.measure y := by
  have p : T.Feasible e (paste (z none) (DP.read z)) := by rw [paste_read]; exact h
  rw [Task.Feasible,Task.zero_iff _ _ e,Spec.product_iff,Spec.product_iff] at p
  obtain ⟨score,⟨le,ls,x,hx⟩,re,rs,y,hy⟩ := p
  let S : T.Point (z none) :=
    ⟨fun i => T.ticket (z none) i (DP.read z i),x,y,T.total (z none),T.measure z⟩
  have g : Reach (T.offered (z none)) (labels e) S := by
    refine ⟨fun i _ => ?_,hx,hy,score.symm,?_⟩
    · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨avail i,decide_eq_true ⟨ls i,rs i⟩⟩,rfl⟩
    exact (sum_labels e (fun i => Task.profit T.high (DP.read z i))).symm
  obtain ⟨Q,hQ,v⟩ := pick_best (nodup_labels e) g
    (show S.score = T.total (z none) from rfl) (fun _ p => score_floor safe ⟨le,re⟩ p)
  refine ⟨T.emit _ Q,?_,v.trans_eq (Task.from_value (pick_ok (nodup_labels e) hQ).1).symm⟩
  rw [select,best_eq,ite_eq_left (And.intro le re),hQ]
  rfl

open Joint.Fast

@[noinline] def seek (kernel : Kernel) (T : DP.Task ι n) (e : Fin d ≃ ι) (b : Band) : Option (VectorZ ι n) :=
  trial T.high b fun x => if b.1 ≤ x ∧ x ≤ b.2 then select kernel T e x else none

theorem seek_eq (safe : Safe T e) {b : Band} (h : T.Feasible e z)
    (avail : ∀ i, DP.read z i ∈ T.choices (z none) i)
    (bound : b.1 ≤ z none ∧ z none ≤ b.2)
    (primary : ∀ y, T.Feasible e y → b.1 ≤ y none ∧ y none ≤ b.2 →
      sign T.high (y none) ≤ sign T.high (z none))
    (optimal : ∀ y, T.Feasible e y → y none = z none →
      ∀ v, sign T.high (y v) ≤ sign T.high (z v)) :
    seek kernel T e b = some z := by
  obtain ⟨y,hy,le⟩ := select_best (kernel := kernel) safe h avail
  obtain ⟨eq,f⟩ := select_ok hy
  have u := Task.separates eq le (optimal y f eq)
  subst y
  unfold seek
  apply trial_best bound
  · rwa [ite_eq_left bound]
  intro x y hit
  split at hit
  next hb =>
    obtain ⟨ey,ok⟩ := select_ok hit
    subst x
    exact primary y ok hb
  contradiction

end ThreePlane.Compute.LR.Packed
