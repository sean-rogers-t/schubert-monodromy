module

public import ThreeGlobal.ExchangeLRDPBoundBase

/-!
# One state per pair of partitions

Minimize the Euler score, breaking ties by maximizing the arm objective.
This computes an optimum at a prescribed score whenever that score is a
lower bound on every complete witness. No bound is needed on prefixes.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Score

section Table

def Loses (x y : ℤ × ℤ) : Prop := y.1 < x.1 ∨ y.1 = x.1 ∧ x.2 < y.2

instance (x y : ℤ × ℤ) : Decidable (Loses x y) := by unfold Loses; infer_instance

variable {A B : Type} [DecidableEq B] [Hashable B]
    (key : A → B) (value : A → ℤ × ℤ)

def better (x : A) (y : Option A) :=
  match y with
  | none => x
  | some z => if Loses (value x) (value z) then z else x

def table (l : List A) : Std.HashMap B A :=
  l.foldr (fun x m => m.insert (key x) (better value x m[key x]?)) ∅

def compact (l : List A) := (table key value l).toList.map Prod.snd

theorem entry (x : A) (l : List A) (b : B) :
    (table key value (x :: l))[b]? =
      if key x = b then some (better value x (table key value l)[b]?)
      else (table key value l)[b]? := by
  rw [show table key value (x :: l) =
      (table key value l).insert (key x) (better value x (table key value l)[key x]?)
        from rfl,Std.HashMap.getElem?_insert]
  split
  next h => rw [beq_iff_eq] at h; subst b; simp
  next h => simp only [beq_iff_eq] at h; rw [ite_eq_right h]

variable {key value} {l : List A} {x : A} {b : B}

theorem found (h : (table key value l)[b]? = some x) : x ∈ l ∧ key x = b := by
  induction l generalizing x with
  | nil => simp [table] at h
  | cons a l ih =>
    rw [entry] at h
    split at h
    next he =>
      rw [Option.some.injEq] at h
      subst x
      unfold better
      split
      · exact ⟨List.mem_cons_self,he⟩
      next y hy =>
        split
        · exact ⟨List.mem_cons_of_mem _ (ih hy).1,(ih hy).2⟩
        exact ⟨List.mem_cons_self,he⟩
    exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem kept (h : x ∈ compact key value l) : x ∈ l := by
  obtain ⟨⟨b,y⟩,hy,rfl⟩ := List.mem_map.mp h
  exact (found (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hy)).1

theorem improve (key : A → B) (value : A → ℤ × ℤ) (h : x ∈ l) :
    ∃ y ∈ compact key value l, key y = key x ∧ ¬ Loses (value y) (value x) := by
  suffices p : ∃ y, (table key value l)[key x]? = some y ∧ ¬ Loses (value y) (value x) by
    obtain ⟨y,hy,le⟩ := p
    exact ⟨y,List.mem_map.mpr ⟨_,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hy,rfl⟩,
      (found hy).2,le⟩
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [entry]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left rfl]
      refine ⟨_,rfl,?_⟩
      unfold better
      split
      · exact fun p => by unfold Loses at p; omega
      split <;> unfold Loses at * <;> omega
    obtain ⟨z,hz,le⟩ := ih h
    rw [hz]
    split
    · refine ⟨_,rfl,?_⟩
      rw [better]
      split <;> unfold Loses at * <;> omega
    exact ⟨z,rfl,le⟩

end Table

theorem compact_nodup {A B : Type} [DecidableEq B] [Hashable B]
    (key : A → B) (value : A → ℤ × ℤ) (xs : List A) :
    ((compact key value xs).map key).Nodup := by
  have eq : ((compact key value xs).map key) = (table key value xs).keys := by
    rw [compact,List.map_map,← Std.HashMap.map_fst_toList_eq_keys]
    refine List.map_congr_left fun p hp => ?_
    rcases p with ⟨b,x⟩
    exact (found (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)).2
  rw [eq]
  exact Std.HashMap.nodup_keys

open DP Product

variable {ι : Type} {n k m s t : ℕ}

def code (x : State ι n k m s t) := (key x.left,key x.right)

def objective (x : State ι n k m s t) := (x.score,x.value)

theorem code_iff {x y : State ι n k m s t} :
    code x = code y ↔ x.left = y.left ∧ x.right = y.right := by
  simp only [code,Prod.mk.injEq,key_injective.eq_iff]

variable [DecidableEq ι] {f : Trans k m} {g : Trans s t}
    {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}

def extend (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (i : ι)
    (l : List (State ι n k m s t)) :=
  compact code objective ((menu i).flatMap fun a => l.flatMap (advance f g i a))

def compute (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (l : List ι) :=
  l.foldr (extend f g menu) [initial ι n k m s t]

/-- No distinctness hypothesis on the visited labels, and no score interval. -/
theorem compute_le (f : Trans k m) (g : Trans s t) (menu : Menu ι n k m s t) (l : List ι) :
    (compute f g menu l).length ≤ (k+m).choose k * (s+t).choose s := by
  let xs := compute f g menu l
  have uniq : (xs.map code).Nodup := by
    cases l with
    | nil => simp [xs,compute]
    | cons i l => exact compact_nodup _ _ _
  let coords (x : State ι n k m s t) := (x.left,x.right)
  have nd : (xs.map coords).Nodup := by
    apply List.Nodup.of_map (f := fun p => (key p.1,key p.2))
    rw [List.map_map]
    exact uniq
  have le := Finset.card_le_univ (xs.map coords).toFinset
  simpa only [List.toFinset_card_of_nodup nd,List.length_map,Fintype.card_prod,
    Product.card] using le

theorem sound (hf : Exact f) (hg : Exact g) (nd : l.Nodup) (h : S ∈ compute f g menu l) :
    Reach menu l S := by
  induction l generalizing S with
  | nil =>
    have e := List.mem_singleton.mp h
    subst S
    exact initial_ok menu
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    change S ∈ extend f g menu i (compute f g menu l) at h
    obtain ⟨a,ha,x⟩ := List.mem_flatMap.mp (kept h)
    obtain ⟨p,hp,z⟩ := List.mem_flatMap.mp x
    obtain ⟨u,hu,x⟩ := List.mem_flatMap.mp z
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp x
    have r := ih nl hp
    constructor
    · intro j hj
      change Function.update p.use i a j ∈ _
      rcases List.mem_cons.mp hj with e|e
      · subst j
        rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i from fun w => ni (w ▸ e))]
      exact r.valid _ e
    · simp only [DP.insert,map_update a ni Ticket.left]
      exact (hf _ _ _).mpr ⟨_,r.left,hu⟩
    · simp only [DP.insert,map_update a ni Ticket.right]
      exact (hg _ _ _).mpr ⟨_,r.right,hv⟩
    · simp only [DP.insert,map_update a ni Ticket.score,List.sum_cons,r.score]
    · simp only [DP.insert,map_update a ni Ticket.value,List.sum_cons,r.value]

theorem complete (hf : Exact f) (hg : Exact g) (h : Reach menu l S) :
    ∃ R ∈ compute f g menu l, code R = code S ∧ ¬ Loses (objective R) (objective S) := by
  induction l generalizing S with
  | nil =>
    refine ⟨_,List.mem_singleton_self _,code_iff.mpr ?_,?_⟩
    · exact ⟨(nil_eq h.left).symm,(nil_eq h.right).symm⟩
    simp [Loses,objective,initial,h.score,h.value]
  | cons i l ih =>
    obtain ⟨x,hx,ex⟩ := (hf _ _ _).mp h.left
    obtain ⟨y,hy,ey⟩ := (hg _ _ _).mp h.right
    let a := S.use i
    let t : State ι n k m s t := ⟨S.use,x,y,S.score-a.score,S.value-a.value⟩
    have ht : Reach menu l t := by
      refine ⟨fun j hj => h.valid j (List.mem_cons_of_mem _ hj),hx,hy,?_,?_⟩
      · simp only [t,h.score,List.map_cons,List.sum_cons,a,add_sub_cancel_left]
      simp only [t,h.value,List.map_cons,List.sum_cons,a,add_sub_cancel_left]
    obtain ⟨R,hR,e,le⟩ := ih ht
    obtain ⟨hl,hr⟩ := code_iff.mp e
    let Q := DP.insert R i a S.left S.right
    have mq : Q ∈ (menu i).flatMap fun b =>
        (compute f g menu l).flatMap (advance f g i b) := by
      refine List.mem_flatMap.mpr ⟨a,h.valid _ List.mem_cons_self,
        List.mem_flatMap.mpr ⟨R,hR,List.mem_flatMap.mpr ⟨S.left,?_,
        List.mem_map.mpr ⟨S.right,?_,rfl⟩⟩⟩⟩
      · rw [hl]
        exact ex
      rw [hr]
      exact ey
    obtain ⟨V,hV,eq,mv⟩ := improve code objective mq
    refine ⟨V,hV,eq,?_⟩
    simp only [Loses,objective,t,Q,DP.insert] at le mv ⊢
    omega

variable {d : ℤ}

def arena (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  (compute transition transition menu l).filter (fun z => z.score = d)

def pick (menu : Menu ι n k m s t) (l : List ι) (d : ℤ) :=
  (arena menu l d).argmax State.value

theorem pick_ok (nd : l.Nodup) (h : pick menu l d = some S) :
    Reach menu l S ∧ S.score = d := by
  have e : S ∈ (arena menu l d).argmax State.value := by rw [← pick,h]; rfl
  obtain ⟨mem,he⟩ := List.mem_filter.mp (List.argmax_mem e)
  exact ⟨sound extend_support extend_support nd mem, of_decide_eq_true he⟩

/-- The target need only bound the full list of realizable witnesses. -/
theorem pick_best (nd : l.Nodup) (h : Reach menu l S) (e : S.score = d)
    (floor : ∀ R, Reach menu l R → d ≤ R.score) :
    ∃ Q, pick menu l d = some Q ∧ S.value ≤ Q.value := by
  obtain ⟨R,hR,_,wins⟩ := complete extend_support extend_support h
  have b := floor R (sound extend_support extend_support nd hR)
  simp only [Loses,objective] at wins
  have le : S.value ≤ R.value := by omega
  have mem : R ∈ arena menu l d := List.mem_filter.mpr
    ⟨hR,decide_eq_true (by omega)⟩
  cases eq : pick menu l d with
  | none =>
    unfold pick at eq
    rw [List.argmax_eq_none.mp eq] at mem
    contradiction
  | some Q =>
    exact ⟨Q,rfl,le.trans (List.le_of_mem_argmax mem
      (show Q ∈ pick menu l d by rw [eq]; rfl))⟩

end ThreePlane.Compute.LR.Score
