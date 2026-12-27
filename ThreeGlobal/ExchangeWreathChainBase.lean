module

public import ThreeGlobal.ExchangeWreathPartitions
public import ThreeGlobal.ExchangeWreathFibers

/-!
# A chain excludes synchronization

The partition by index and equality of the second coordinate inside a
synchronization class are both invariant. A class with two indices makes
these partitions incomparable. The chain condition descends to quotients.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I} {f : Ω → I}
  {g : G} {δ : Q} {σ : I → Perm Λ}

theorem Sends.apply (h : Sends π q α e g δ σ) (x : Ω) :
    e (π g x) = (q δ (e x).1,α (σ (e x).1) (e x).2) := by
  obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
  rw [e.apply_symm_apply,h i]

theorem Sends.first (h : Sends π q α e g δ σ) (x : Ω) :
    (e (π g x)).1 = q δ (e x).1 := congrArg Prod.fst (h.apply x)

theorem Transport.projects (tr : Transport π q α e B) :
    Projects π q (fun x => (e x).1) := by
  constructor
  · intro g
    obtain ⟨δ,_,_,hg⟩ := tr.forward g
    exact ⟨δ,hg.first⟩
  intro δ
  obtain ⟨g,_,_,hg⟩ := tr.covers δ
  exact ⟨g,hg.first⟩

theorem Projects.pull (pr : Projects π q f) (inv : Invariant q B) :
    Invariant π (B.comap f) := by
  intro g x y
  obtain ⟨δ,h⟩ := pr.forward g
  change B.r (f (π g x)) (f (π g y)) ↔ _
  rw [h,h]
  exact inv δ _ _

theorem Chain.descend (chain : Chain π) (pr : Projects π q f)
    (onto : Function.Surjective f) : Chain q := by
  intro R T hr ht
  have le {R T : Setoid I} (h : R.comap f ≤ T.comap f) : R ≤ T := by
    intro i j
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨y,rfl⟩ := onto j
    exact @h x y
  exact (chain _ _ (pr.pull hr) (pr.pull ht)).imp le le

theorem first_surjective [Nonempty Y] (e : Ω ≃ I × Y) :
    Function.Surjective (fun x => (e x).1) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty Y)
  exact fun i => ⟨e.symm (i,a),congrArg Prod.fst (e.apply_symm_apply _)⟩

theorem Chain.discrete [Nontrivial Y] (chain : Chain π) (tr : Transport π q α e B)
    (inv : Invariant q B) : B = ⊥ := by
  let C := (⊥ : Setoid I).comap (fun x => (e x).1)
  let T : Setoid Ω := {
    r x y := B.r (e x).1 (e y).1 ∧ (e x).2 = (e y).2
    iseqv := ⟨fun _ => ⟨B.refl _,rfl⟩,fun t => ⟨B.symm t.1,t.2.symm⟩,
      fun t u => ⟨B.trans t.1 u.1,t.2.trans u.2⟩⟩ }
  have ht : Invariant π T := by
    apply invariant_iff.mpr
    intro g x y t
    obtain ⟨δ,σ,hc,hg⟩ := tr.forward g
    change B.r (e (π g x)).1 (e (π g y)).1 ∧ (e (π g x)).2 = (e (π g y)).2
    rw [hg.apply,hg.apply]
    exact ⟨(inv δ _ _).mpr t.1,by dsimp; rw [hc _ _ t.1,t.2]⟩
  apply le_bot_iff.mp
  intro i j hij
  obtain ⟨a,b,ne⟩ := exists_pair_ne Y
  rcases chain C T (tr.projects.pull (invariant_bot q)) ht with h|h
  · have rel : C.r (e.symm (i,a)) (e.symm (i,b)) := by
      change (e _).1 = (e _).1
      rw [e.apply_symm_apply,e.apply_symm_apply]
    have eq := (h rel).2
    rw [e.apply_symm_apply,e.apply_symm_apply] at eq
    exact (ne eq).elim
  have rel : T.r (e.symm (i,a)) (e.symm (j,a)) := by
    change B.r (e _).1 (e _).1 ∧ (e _).2 = (e _).2
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact ⟨hij,rfl⟩
  have eq : (e (e.symm (i,a))).1 = (e (e.symm (j,a))).1 := h rel
  rw [e.apply_symm_apply,e.apply_symm_apply] at eq
  exact eq

theorem Recursive.full (h : Recursive π) (chain : Chain π) : Full π := by
  induction h with
  | point one => exact .point one
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ _ e _ lo hi inv _ stage ih =>
    have := subset_nontrivial lo hi
    have bot := chain.discrete stage.transport inv
    have prev := ih (chain.descend stage.transport.projects (first_surjective e))
    exact Full.layer prev lo hi (bot ▸ stage)

end ThreePlane.Exchange.Wreath

