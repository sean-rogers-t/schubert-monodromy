module

public import ThreeGlobal.ExchangeComplexityScore
public import ThreeGlobal.ExchangeLRFastPin

/-!
# The Euler lower bound for the three searches

Every pair of successful support tests permits evaluating the Euler
pairing on a nested pair around the same solution. The mixed inequality
supplies the required sign for the meeting search. The lower and upper
cuts already carry the two analogous inequalities.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Score

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m s t d : ℕ}
    {ar : ι → Arrows n L} {r w : VectorZ ι n}

section Geometry

variable [Fintype ι]

def Safe (T : DP.Task ι n) (e : Fin d ≃ ι) : Prop :=
  ∀ z : VectorZ ι n,
    Inside.fitsWith e T.first.ambient (applyAt T.first.rule z) = true →
    Inside.fitsWith e T.second.ambient (applyAt T.second.rule z) = true →
      0 ≤ euler (applyAt T.source z) (applyAt T.target z)

theorem meet_safe (o : Ordinary r) (e : Fin d ≃ ι) : Safe (meetings r) e := by
  obtain ⟨u,q,⟨H⟩⟩ := o.copy
  intro z left right
  obtain ⟨A,a⟩ := (Inside.belowWith q H o.left e z).mp left
  obtain ⟨B,b⟩ := (Inside.aboveWith q H o.right e (r-z)).mp right
  have p := mixed q.free H.property.1 A.property.1 B.property.1 a b
  rw [A.property.2,B.property.2,← add_sub_assoc] at p
  exact p

variable [Encodable ι] [DecidableEq ι] [CharZero K] [IsAlgClosed L]
    {H : Fiber ar r} {U R : Packet ι n L}

theorem down_safe (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Lower ar H.val w U) : Safe (downward r w) e := by
  obtain ⟨u,p,⟨X⟩⟩ := o.copy
  intro z left _
  have nested := (Profiles.below p X z).mpr ((Inside.belowWith p X o.left e z).mp left)
  obtain ⟨A,a⟩ := (Profiles.below q H z).mp nested
  have ok := h.bound A.val A.property.1 a
  rw [A.property.2] at ok
  exact ok

theorem up_safe (o : Ordinary r) (e : Fin d ≃ ι) (q : Problem K ar r)
    (h : Upper ar H.val w R) : Safe (upward r w) e := by
  obtain ⟨u,p,⟨X⟩⟩ := o.copy
  intro z left _
  have inc := (Inside.aboveWith p X o.right e (z-r)).mp left
  rw [add_sub_cancel] at inc
  obtain ⟨A,a⟩ := (Profiles.above q H z).mp ((Profiles.above p X z).mpr inc)
  have ok := h.bound A.val A.property.1 a
  rw [A.property.2] at ok
  exact ok

end Geometry

variable {T : DP.Task ι n} {e : Fin d ≃ ι} {c : ℤ} {z : VectorZ ι n}

section Witness

variable [Fintype ι] {S : T.Point c}

theorem readback (hc : T.first.center c ∧ T.second.center c)
    (p : Reach (T.offered c) (labels e) S) :
    let z := T.emit c S
    Inside.fitsWith e T.first.ambient (applyAt T.first.rule z) = true ∧
    Inside.fitsWith e T.second.ambient (applyAt T.second.rule z) = true ∧
    euler (applyAt T.source z) (applyAt T.target z) = -T.total c + S.score := by
  have v := Task.from_menu p
  dsimp only [Task.emit]
  rw [Spec.product_iff,Spec.product_iff]
  refine ⟨⟨hc.1,fun i => (v i).2.1,S.left,?_⟩,⟨hc.2,fun i => (v i).2.2,S.right,?_⟩,?_⟩
  · have eq (i) : T.first.shape c i (S.use i).arm = (S.use i).left :=
      congrArg Ticket.left (v i).1
    simp only [eq]
    exact p.left
  · have eq (i) : T.second.shape c i (S.use i).arm = (S.use i).right :=
      congrArg Ticket.right (v i).1
    simp only [eq]
    exact p.right
  have eq (i) : T.score c i (S.use i).arm = (S.use i).score :=
    congrArg Ticket.score (v i).1
  rw [euler_arms,Task.total,neg_neg,p.score,sum_labels]
  change _ + ∑ i, T.score c i (S.use i).arm = _
  simp only [eq]
  rfl

theorem score_floor (h : Safe T e) (hc : T.first.center c ∧ T.second.center c)
    (p : Reach (T.offered c) (labels e) S) : T.total c ≤ S.score := by
  obtain ⟨left,right,eq⟩ := readback hc p
  have ok := h _ left right
  rw [eq] at ok
  omega

end Witness

variable [DecidableEq ι]

/-- Share both partition indexes and force the second support at most once per pair. -/
def best (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  let first := Thunk.mk fun _ => Product.index k m
  let second := Thunk.mk fun _ => Product.index s t
  let v := l.foldr (fun i states =>
    compact code objective ((menu i).flatMap fun a =>
      states.flatMap (Fast.cross (Fast.step first) (Fast.step second) i (Fast.item a)))) [initial ι n k m s t]
  (v.filter (fun z => z.score = d)).argmax State.value

theorem best_eq (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :
    best menu l d = pick menu l d := by
  simp only [best,Fast.step_eq,Fast.cross_eq,Fast.item_eq]
  rfl

def select (T : DP.Task ι n) (e : Fin d ≃ ι) (c : ℤ) : Option (VectorZ ι n) :=
  if T.first.center c ∧ T.second.center c then
    (best (T.offered c) (DP.labels e) (T.total c)).map (T.emit c)
  else none

variable [Fintype ι]

theorem select_ok (h : select T e c = some z) : z none = c ∧ T.Feasible e z := by
  rw [select,best_eq] at h
  split at h
  next hc =>
    obtain ⟨S,hS,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,hs⟩ := pick_ok (nodup_labels e) hS
    obtain ⟨left,right,eq⟩ := readback hc p
    exact ⟨rfl,by rw [eq,hs,neg_add_cancel],left,right⟩
  contradiction

theorem select_best (safe : Safe T e) (h : T.Feasible e z) (avail : ∀ i, DP.read z i ∈ T.choices (z none) i) :
    ∃ y, select T e (z none) = some y ∧ T.measure z ≤ T.measure y := by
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

@[noinline] def seek (T : DP.Task ι n) (e : Fin d ≃ ι) (b : Band) : Option (VectorZ ι n) :=
  trial T.high b fun x => if b.1 ≤ x ∧ x ≤ b.2 then select T e x else none

theorem seek_eq (safe : Safe T e) {b : Band} (h : T.Feasible e z)
    (avail : ∀ i, DP.read z i ∈ T.choices (z none) i)
    (bound : b.1 ≤ z none ∧ z none ≤ b.2)
    (primary : ∀ y, T.Feasible e y → b.1 ≤ y none ∧ y none ≤ b.2 →
      sign T.high (y none) ≤ sign T.high (z none))
    (optimal : ∀ y, T.Feasible e y → y none = z none →
      ∀ v, sign T.high (y v) ≤ sign T.high (z v)) :
    seek T e b = some z := by
  obtain ⟨y,hy,le⟩ := select_best safe h avail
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

end ThreePlane.Compute.LR.Score
