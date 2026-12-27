module

public import ThreeGlobal.ExchangeWreathMinimal

/-!
# Changing coordinates over the same parts

Agreement of the fiber relations identifies the two base actions. Full
independence in the old coordinates lets us realize any given stabilizer
restriction on just one fiber in the new coordinates.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q H I J Ω Λ L Y X : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {q : Q →* Perm I} {h : H →* Perm J}
  {α : Perm Λ →* Perm Y} {β : Perm L →* Perm X}
  {e : Ω ≃ I × Y} {d : Ω ≃ J × X} {B : Setoid J}

theorem equiv_of_fibers [Nonempty X] [Nonempty Y] (eq : fibers e = fibers d) :
    ∃ a : I ≃ J, ∀ x, a (e x).1 = (d x).1 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let a (i : I) := (d (e.symm (i,y))).1
  have ha (x : Ω) : a (e x).1 = (d x).1 := by
    rw [← fibers_iff,← eq,fibers_iff,e.apply_symm_apply]
  have inj : Function.Injective a := by
    intro i j r
    exact fibers_pair.mp (eq.symm ▸ (show (fibers d).r (e.symm (i,y)) (e.symm (j,y)) from r))
  have onto : Function.Surjective a := by
    intro j
    obtain ⟨x,rfl⟩ := first_surjective d j
    exact ⟨_,ha x⟩
  exact ⟨Equiv.ofBijective a ⟨inj,onto⟩,ha⟩

theorem same_base [Nonempty Y] {a : I ≃ J}
    (ha : ∀ x, a (e x).1 = (d x).1)
    (pr : Projects π q (fun x => (e x).1)) (old : Projects π h (fun x => (d x).1)) :
    SameAction q h a := by
  have agree {g δ k} (hg : ∀ x, (e (π g x)).1 = q δ (e x).1)
      (hk : ∀ x, (d (π g x)).1 = h k (d x).1) (i : I) : a (q δ i) = h k (a i) := by
    obtain ⟨x,rfl⟩ := first_surjective e i
    change a (q δ (e x).1) = h k (a (e x).1)
    rw [← hg,ha,ha,hk]
  constructor
  · intro δ
    obtain ⟨g,hg⟩ := pr.backward δ
    obtain ⟨k,hk⟩ := old.forward g
    exact ⟨k,agree hg hk⟩
  intro k
  obtain ⟨g,hk⟩ := old.backward k
  obtain ⟨δ,hg⟩ := pr.forward g
  exact ⟨δ,agree hg hk⟩

theorem Exact.change_full [Finite I] [Nonempty X] [Nonempty Y]
    (old : Exact π h β d ⊥) (eq : fibers e = fibers d)
    (tr : Transport π q α e ⊥) (stab : ∀ i p, ∃ g, At π α e g i i p)
    (prev : Full h) : Full q ∧ Exact π q α e ⊥ := by
  obtain ⟨a,ha⟩ := equiv_of_fibers eq
  have same := same_base ha tr.projects old.transport.projects
  refine ⟨prev.transfer same.symm,tr.exact_of_local (fun i p => ?_)⟩
  obtain ⟨g,hg⟩ := stab i p
  obtain ⟨δ,σ,_,s⟩ := old.forward g
  have pos (j : I) (y : Y) : (d (e.symm (j,y))).1 = a j := by
    rw [← ha,e.apply_symm_apply]
  have fixed : h δ (a i) = a i := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    have at_i := s.first (e.symm (i,y))
    rw [hg.apply,pos,pos] at at_i
    exact at_i.symm
  obtain ⟨k,hk,off⟩ := old.isolate (a i) (σ (a i))
  have at_i : At π α e k i i p := by
    intro y
    have eg : π k (e.symm (i,y)) = π g (e.symm (i,y)) := by
      obtain ⟨⟨j,x⟩,r⟩ := d.symm.surjective (e.symm (i,y))
      have ji := pos i y
      rw [← r,d.apply_symm_apply] at ji
      change j = a i at ji
      subst j
      rw [← r,hk,(s _).apply,fixed]
    rw [eg,hg]
  refine ⟨k,fun j ij => ?_,fun j ij y => ?_⟩
  · change i = j at ij
    exact ij ▸ at_i
  have fix : π k (e.symm (j,y)) = e.symm (j,y) := by
    obtain ⟨⟨l,x⟩,r⟩ := d.symm.surjective (e.symm (j,y))
    have lj := pos j y
    rw [← r,d.apply_symm_apply] at lj
    change l = a j at lj
    subst l
    rw [← r,off (a j) (fun eq => ij (a.injective eq))]
  rw [fix,e.apply_symm_apply,map_one,Perm.one_apply]

theorem transport_self {q : G →* Perm I}
    (tr : ∀ g, ∃ σ, Sends π q α e g g σ) : Transport π q α e ⊥ := by
  have aux (g : G) : ∃ σ, Constant ⊥ σ ∧ Sends π q α e g g σ := by
    obtain ⟨σ,s⟩ := tr g
    exact ⟨σ,constant_bot _,s⟩
  exact ⟨fun g => ⟨g,aux g⟩,fun g => ⟨g,aux g⟩⟩

end ThreePlane.Exchange.Wreath

