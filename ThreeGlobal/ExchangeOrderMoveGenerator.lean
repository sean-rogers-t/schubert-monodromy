module

public import ThreeGlobal.ExchangeOrderMovePair

/-!
# Signed movements realize all consecutive exchange sizes

One internal generator and one parent suffice for the whole layer.
The two positive children need not be distinct when u = 0. This case
is used to compare distances inside a child to the next outer level.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Q Ω I Λ Z D : Type} [Group G] [Group Q] [LinearOrder D]
    {π : G →* Perm Ω} {q : Q →* Perm I} {g : G} {S : Set G} {j : ℕ}
    {e : Ω ≃ I × Subsets Λ j} {d : Ω → Ω → D} {s : Ω → Z}

theorem Exact.family_same (stage : Exact π q (subsetAction Λ j) e ⊥)
    (near : NearestEdges e d) (inv : Function.Involutive (π g))
    (cmp : Comparison (π g) d s) {x y : Ω} (same : (e x).1 = (e y).1)
    (moved : (e (π g x)).1 ≠ (e x).1) : s x = s y := by
  obtain ⟨δ,σ,_,act⟩ := stage.forward g
  exact (cmp.oriented near inv).family (fun i => ⟨_,_,act i⟩) same moved

theorem Comparison.longer (cmp : Comparison (π g) d s)
    (inv : Function.Involutive (π g)) {x y : Ω} (mx : π g x ≠ x) (my : π g y ≠ y)
    (same : s x = s y) : d x y < d x (π g y) := by
  have diff : s x ≠ s (π g y) := by rw [same]; exact (cmp.flip _ my).symm
  have lt := cmp.shorter _ _ mx ((π g).injective.ne my) diff
  rwa [inv] at lt

variable [Fintype Λ] [DecidableEq Λ]

theorem Oriented.order_step (o : Oriented π e g s) {i : I} {a b : Λ} (ab : a ≠ b)
    (m : At π (subsetAction Λ j) e g i i (swap a b))
    (hi : 2*j ≤ Fintype.card Λ) {u : ℕ} (lt : u < j) :
    ∃ x y, (e x).1 = i ∧ (e y).1 = i ∧ (e (π g y)).1 = i ∧
      π g x ≠ x ∧ π g y ≠ y ∧ s x = s y ∧
      ((e x).2.val \ (e y).2.val).card = u ∧
      ((e x).2.val \ (e (π g y)).2.val).card = u+1 := by
  obtain ⟨x,y,ax,bx,ay,by',dx,dy⟩ := exchange_pair ab hi lt
  have sx : swap a b a ∉ x.val := by rwa [swap_apply_left]
  have sy : swap a b a ∉ y.val := by rwa [swap_apply_left]
  refine ⟨e.symm (i,x),e.symm (i,y),?_,?_,?_,
    m.moves_slice ax sx,m.moves_slice ay sy,o.slice m ax sx ay sy,?_,?_⟩
  · rw [e.apply_symm_apply]
  · rw [e.apply_symm_apply]
  · rw [m]
  · rw [e.apply_symm_apply,e.apply_symm_apply]
    exact dx
  rw [e.apply_symm_apply,m]
  exact dy

variable [Fintype I] [Nonempty I]

theorem Exact.internal_swap (stage : Exact π q (subsetAction Λ j) e ⊥)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (gen : Generates π S)
    (inv : ∀ g ∈ S, Function.Involutive (π g))
    (orient : ∀ g ∈ S, ∃ s : Ω → Z, Oriented π e g s) :
    ∃ g ∈ S, ∃ i a b, a ≠ b ∧ At π (subsetAction Λ j) e g i i (swap a b) := by
  have := subset_nontrivial lo hi
  have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg,x,within,moved⟩ :=
    stage.moving_generator (subsetAction_injective lo (by omega)) gen inv
  obtain ⟨⟨i,t⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨δ,σ,_,act⟩ := stage.forward g
  have m := act i
  rw [m.apply,fibers_pair] at within
  rw [← within] at m
  have nontriv : σ i ≠ 1 := by
    intro h
    rw [m.apply,h,map_one,Perm.one_apply] at moved
    exact moved rfl
  obtain ⟨a,ha⟩ : ∃ a, σ i a ≠ a := by
    by_contra! fixed
    exact nontriv (Perm.ext fixed)
  obtain ⟨s,o⟩ := orient g hg
  refine ⟨g,hg,i,a,σ i a,ha.symm,?_⟩
  rw [← o.letter_swap m (inv g hg) lo hi ha]
  exact m

theorem Exact.order_step (stage : Exact π q (subsetAction Λ j) e ⊥)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (near : NearestEdges e d)
    (gen : Generates π S) (inv : ∀ g ∈ S, Function.Involutive (π g))
    (cmp : ∀ g ∈ S, ∃ s : Ω → Z, Comparison (π g) d s) :
    ∃ g ∈ S, ∃ i, ∀ u < j, ∃ x y, (e x).1 = i ∧ (e y).1 = i ∧ (e (π g y)).1 = i ∧
      π g x ≠ x ∧ π g y ≠ y ∧ ((e x).2.val \ (e y).2.val).card = u ∧
      ((e x).2.val \ (e (π g y)).2.val).card = u+1 ∧ d x y < d x (π g y) := by
  obtain ⟨g,hg,i,a,b,ab,m⟩ := stage.internal_swap lo hi gen inv (Z := Z) (by
    intro g hg
    obtain ⟨s,c⟩ := cmp g hg
    exact ⟨s,c.oriented near (inv g hg)⟩)
  obtain ⟨s,c⟩ := cmp g hg
  refine ⟨g,hg,i,fun u lt => ?_⟩
  obtain ⟨x,y,hx,hy,hy',mx,my,same,dx,dy⟩ :=
    (c.oriented near (inv g hg)).order_step ab m hi lt
  exact ⟨x,y,hx,hy,hy',mx,my,dx,dy,c.longer (inv g hg) mx my same⟩

end ThreePlane.Exchange.Wreath
