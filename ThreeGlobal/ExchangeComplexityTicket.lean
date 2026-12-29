module

public import ThreeGlobal.ExchangeComplexityScoreTask

/-!
# Compress the arm menus before multiplying

Two tickets with identical factors act on both shape accumulators in
the same way. Prefer the lower score, then the higher signed arm value.
A second application of the same comparison selects one retained state
per pair of outputs.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open DP Product

variable {ι : Type} {n k m s t : ℕ}

/-- A record boundary prevents eta expansion of a prepared closure in compiled code. -/
structure Next (k m : ℕ) where
  query : DP.Trans k m

/-- Prepare each binary transition once per rectangle and center. -/
structure Kernel where
  step : ∀ {k m : ℕ}, Thunk (Product.Index k m) → Next k m
  degree : ∀ {k m : ℕ}, List (Product.Part k m) → ℕ
  step_eq : ∀ {k m : ℕ} (I : Thunk (Product.Index k m)), (step I).query = Product.transition
  degree_eq : ∀ {k m : ℕ} (l : List (Product.Part k m)), degree l = Product.Hybrid.degree l

def keyOf (x : Ticket n k m s t) := (key x.left,key x.right)

def valueOf (x : Ticket n k m s t) := (x.score,x.value)

theorem key_iff {a b : Ticket n k m s t} :
    keyOf a = keyOf b ↔ a.left = b.left ∧ a.right = b.right := by
  simp only [keyOf,Prod.mk.injEq,key_injective.eq_iff]

def pack (menu : Menu ι n k m s t) : Menu ι n k m s t :=
  fun i => Score.compact keyOf valueOf (menu i)

theorem pack_le (menu : Menu ι n k m s t) (i : ι) :
    (pack menu i).length ≤ (menu i).length := by
  have nd : (pack menu i).Nodup :=
    List.Nodup.of_map keyOf (Score.compact_nodup keyOf valueOf (menu i))
  exact nd.length_le_of_subset (fun _ h => Score.kept h)

theorem pack_shapes (menu : Menu ι n k m s t) (i : ι) :
    (pack menu i).length ≤ (k+m).choose k * (s+t).choose s := by
  let xs := pack menu i
  let coords (x : Ticket n k m s t) := (x.left,x.right)
  have nd : (xs.map coords).Nodup := by
    apply List.Nodup.of_map (f := fun p => (key p.1,key p.2))
    rw [List.map_map]
    exact Score.compact_nodup keyOf valueOf (menu i)
  have le := Finset.card_le_univ (xs.map coords).toFinset
  simpa only [List.toFinset_card_of_nodup nd,List.length_map,Fintype.card_prod,
    Product.card] using le

variable {f : Trans k m} {g : Trans s t}
    {menu : Menu ι n k m s t} {l : List ι} {S : State ι n k m s t}

theorem unpack (p : Reach (pack menu) l S) : Reach menu l S :=
  ⟨fun i hi => Score.kept (p.valid i hi),p.left,p.right,p.score,p.value⟩

variable [DecidableEq ι]

theorem complete (hf : Exact f) (hg : Exact g) (h : Reach menu l S) :
    ∃ R ∈ Score.compute f g (pack menu) l, Score.code R = Score.code S ∧
      ¬ Score.Loses (Score.objective R) (Score.objective S) := by
  induction l generalizing S with
  | nil =>
    refine ⟨_,List.mem_singleton_self _,Score.code_iff.mpr ?_,?_⟩
    · exact ⟨(nil_eq h.left).symm,(nil_eq h.right).symm⟩
    simp [Score.Loses,Score.objective,initial,h.score,h.value]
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
    obtain ⟨hl,hr⟩ := Score.code_iff.mp e
    obtain ⟨u,hu,ef,win⟩ := Score.improve keyOf valueOf (x := a) (h.valid i List.mem_cons_self)
    obtain ⟨ul,ur⟩ := key_iff.mp ef
    let Q := DP.insert R i u S.left S.right
    have mq : Q ∈ (pack menu i).flatMap fun b =>
        (Score.compute f g (pack menu) l).flatMap (advance f g i b) := by
      refine List.mem_flatMap.mpr ⟨u,hu,
        List.mem_flatMap.mpr ⟨R,hR,List.mem_flatMap.mpr ⟨S.left,?_,
        List.mem_map.mpr ⟨S.right,?_,rfl⟩⟩⟩⟩
      · rw [hl,ul]
        exact ex
      rw [hr,ur]
      exact ey
    obtain ⟨V,hV,eq,mv⟩ := Score.improve Score.code Score.objective mq
    refine ⟨V,hV,eq,?_⟩
    simp only [Score.Loses,Score.objective,t,Q,DP.insert,valueOf] at le mv win ⊢
    omega

variable {d : ℤ}

theorem pick_ok (nd : l.Nodup) (h : Score.pick (pack menu) l d = some S) :
    Reach menu l S ∧ S.score = d := by
  obtain ⟨p,q⟩ := Score.pick_ok nd h
  exact ⟨unpack p,q⟩

/-- The target need only bound the full list of realizable witnesses. -/
theorem pick_best (nd : l.Nodup) (h : Reach menu l S) (e : S.score = d)
    (floor : ∀ R, Reach menu l R → d ≤ R.score) :
    ∃ Q, Score.pick (pack menu) l d = some Q ∧ S.value ≤ Q.value := by
  obtain ⟨R,hR,_,wins⟩ := complete extend_support extend_support h
  have b := floor R (unpack (Score.sound extend_support extend_support nd hR))
  simp only [Score.Loses,Score.objective] at wins
  have le : S.value ≤ R.value := by omega
  have mem : R ∈ Score.arena (pack menu) l d := List.mem_filter.mpr
    ⟨hR,decide_eq_true (by omega)⟩
  cases eq : Score.pick (pack menu) l d with
  | none =>
    unfold Score.pick at eq
    rw [List.argmax_eq_none.mp eq] at mem
    contradiction
  | some Q =>
    exact ⟨Q,rfl,le.trans (List.le_of_mem_argmax mem
      (show Q ∈ Score.pick (pack menu) l d by rw [eq]; rfl))⟩

end ThreePlane.Compute.LR.Packed
