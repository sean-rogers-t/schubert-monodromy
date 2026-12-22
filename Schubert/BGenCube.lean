module

public import Schubert.BGenBoundary
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Lifting all cells of a branched cover with ramification only over vertices -/

noncomputable section
namespace Schubert.BGen
open Set Metric Topology Filter
open scoped Classical

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} {D : Set X} {d : ℕ}

theorem lift_open_cell [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (cov : IsCoveringMapOn p Dᶜ) (f : C(A,X))
    (good : ∀ x, f x ∉ D) (x : A) (e : Fin d ≃ ↥(p ⁻¹' {f x})) :
    ∃ L : Fin d → C(A,Y), (∀ j a, p (L j a) = f a) ∧
      (∀ a, Function.Injective (fun j => L j a)) ∧
      ∀ a y, p y = f a → ∃ j, L j a = y := by
  have lifts (j : Fin d) := cov.existsUnique_continuousMap_lifts f
    (a₀:=x) (e₀:=(e j).val) (e j).property good
  choose L h using fun j => (lifts j).exists
  refine ⟨L,fun j a => congrFun (h j).2 a,?_,?_⟩
  · intro a j k eq
    have same := (cov.existsUnique_continuousMap_lifts f (a₀:=a) (e₀:=L k a)
      (congrFun (h k).2 a) good).unique (y₁:=L j) (y₂:=L k) ⟨eq,(h j).2⟩ ⟨rfl,(h k).2⟩
    apply e.injective
    exact Subtype.ext ((h j).1.symm.trans ((congrArg (fun g : C(A,Y) => g x) same).trans (h k).1))
  · intro a y hy
    obtain ⟨g,⟨ga,pg⟩,_⟩ := cov.existsUnique_continuousMap_lifts f hy good
    let j := e.symm ⟨g x,congrFun pg x⟩
    have gx : g x = (e j).val := congrArg Subtype.val (e.apply_symm_apply ⟨g x,congrFun pg x⟩).symm
    have eq := (lifts j).unique (h j) (y₂:=g) ⟨gx,pg⟩
    exact ⟨j,by rw [eq,ga]⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [T2Space X] [T2Space Y]
    [CompactSpace Y] {F : A → X}

/- Lifted labels may coalesce on approach to a branch value. They exhaust
the entire limiting fiber because the projection is open there. -/
omit [CompactSpace Y] [T2Space X] in
theorem closure_labels (op : IsOpenMap p) (cf : ContinuousOn F (closedBall 0 1))
    (G : Fin d → A → Y) (cg : ∀ j, ContinuousOn (G j) (closedBall 0 1))
    (sur : ∀ x ∈ ball 0 1, ∀ y, p y = F x → ∃ j, G j x = y) :
    ∀ x ∈ closedBall 0 1, ∀ y, p y = F x → ∃ j, G j x = y := by
  intro x hx y hy
  have mem : x ∈ closure (ball 0 1) := by rwa [closure_ball _ one_ne_zero]
  have := mem_closure_iff_nhdsWithin_neBot.mp mem
  by_contra! bad
  have hh (j) := t2_separation (bad j)
  choose U V u v a b dis using hh
  let W := ⋂ j, V j
  have ow : IsOpen W := isOpen_iInter_of_finite v
  have my : y ∈ W := mem_iInter.mpr b
  have nb : p '' W ∈ 𝓝 (F x) := (op W ow).mem_nhds ⟨y,my,hy⟩
  have hz : ∀ᶠ t in 𝓝[ball 0 1] x, ∀ j, G j t ∈ U j :=
    eventually_all.mpr (fun j => ((cg j x hx).mono ball_subset_closedBall) ((u j).mem_nhds (a j)))
  obtain ⟨t,⟨z,hz',e⟩,hu,ht⟩ := (Eventually.and
    (show ∀ᶠ t in 𝓝[ball 0 1] x, F t ∈ p '' W from ((cf x hx).mono ball_subset_closedBall) nb)
    (hz.and eventually_mem_nhdsWithin)).exists
  obtain ⟨j,rfl⟩ := sur t ht z e
  exact Set.disjoint_left.mp (dis j) (hu j) (mem_iInter.mp hz' j)

omit [CompactSpace Y] [T2Space X] [T2Space Y] in
theorem separate_labels (cov : IsCoveringMapOn p Dᶜ)
    (G : Fin d → A → Y) (cg : ∀ j, ContinuousOn (G j) (closedBall 0 1))
    (over : ∀ j x, x ∈ closedBall 0 1 → p (G j x) = F x)
    (inj : ∀ x ∈ ball 0 1, Function.Injective (fun j => G j x)) :
    ∀ x ∈ closedBall 0 1, F x ∉ D → Function.Injective (fun j => G j x) := by
  intro x hx ord j k e
  change G j x = G k x at e
  have mem : x ∈ closure (ball 0 1) := by rwa [closure_ball _ one_ne_zero]
  have := mem_closure_iff_nhdsWithin_neBot.mp mem
  have good : p (G j x) ∈ Dᶜ := by rw [over _ _ hx]; exact ord
  obtain ⟨φ,hφ,eq⟩ := cov.isLocalHomeomorphOn (G j x) good
  have near : φ.source ∈ 𝓝 (G j x) := φ.open_source.mem_nhds hφ
  have a : ∀ᶠ t in 𝓝[ball 0 1] x, G j t ∈ φ.source :=
    ((cg j x hx).mono ball_subset_closedBall) near
  have b : ∀ᶠ t in 𝓝[ball 0 1] x, G k t ∈ φ.source :=
    ((cg k x hx).mono ball_subset_closedBall) (e ▸ near)
  obtain ⟨t,hj,hk,ht⟩ := (a.and (b.and eventually_mem_nhdsWithin)).exists
  have h := ball_subset_closedBall ht
  apply inj t ht
  apply φ.injOn hj hk
  exact (congrFun eq (G j t)).symm.trans ((over j t h).trans ((over k t h).symm.trans (congrFun eq (G k t))))

theorem cube_lifts [LocallyPathConnectedSpace A] (cp : Continuous p) (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (op : IsOpenMap p) (cov : IsCoveringMapOn p Dᶜ)
    (size : ∀ x ∉ D, Nat.card (p ⁻¹' {x}) = d)
    (cf : ContinuousOn F (closedBall 0 1)) (good : ∀ x ∈ ball 0 1, F x ∉ D) :
    ∃ G : Fin d → A → Y, (∀ j, ContinuousOn (G j) (closedBall 0 1)) ∧
      (∀ j x, x ∈ closedBall 0 1 → p (G j x) = F x) ∧
      (∀ x ∈ closedBall 0 1, F x ∉ D → Function.Injective (fun j => G j x)) ∧
      ∀ x ∈ closedBall 0 1, ∀ y, p y = F x → ∃ j, G j x = y := by
  let B := ball (0:A) 1
  let := contractibleSpace_ball (x:=(0:A)) zero_lt_one
  let := (isOpen_ball (x:=(0:A)) (ε:=(1:ℝ))).locallyPathConnectedSpace
  let f : C(B,X) := ⟨B.domRestrict F,continuousOn_iff_continuous_domRestrict.mp
    (cf.mono ball_subset_closedBall)⟩
  let z : B := ⟨0,mem_ball_self one_pos⟩
  let := (fin (f z)).fintype
  let e : Fin d ≃ ↥(p ⁻¹' {f z}) := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]; exact size _ (good 0 z.property))).symm
  obtain ⟨L,hL,iL,sL⟩ := lift_open_cell cov f (fun x => good x x.property) z e
  let g (j : Fin d) (x : A) := if h : x ∈ B then L j ⟨x,h⟩ else L j z
  have eg (j) (x : B) : g j x.val = L j x := by simp [g,x.property]
  have cg (j) : ContinuousOn (g j) B := by
    rw [continuousOn_iff_continuous_domRestrict,show B.domRestrict (g j) = L j from funext (eg j)]
    exact (L j).continuous
  have over (j) (x : A) (hx : x ∈ B) : p (g j x) = F x :=
    (congrArg p (eg j ⟨x,hx⟩)).trans (hL j ⟨x,hx⟩)
  choose G hG agree proj using fun j => lift_closed cp fin cf (cg j) (over j)
  have eq (x : A) (hx : x ∈ B) (j) : G j x = L j ⟨x,hx⟩ := (agree j hx).trans (eg j ⟨x,hx⟩)
  refine ⟨G,hG,proj,separate_labels cov G hG proj ?_,closure_labels op cf G hG ?_⟩
  · intro x hx j k he
    exact iL ⟨x,hx⟩ ((eq x hx j).symm.trans (he.trans (eq x hx k)))
  intro x hx y hy
  obtain ⟨j,hj⟩ := sL ⟨x,hx⟩ y hy
  exact ⟨j,(eq x hx j).trans hj⟩

end Schubert.BGen
