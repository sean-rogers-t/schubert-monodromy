module

public import ThreeGlobal.ExchangeGridThreshold

/-!
# Projection of the local test along a full layer
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {σ : Perm Ω} {δ : Perm I}

theorem Numbering.descend_perm [Nonempty (Subsets Λ j)] (a : Numbering q xs w)
    (h : ∀ x y, stepNumber e w (σ x) (σ y) = stepNumber e w x y) :
    ∃ δ : Perm I, (∀ x, (e (σ x)).1 = δ (e x).1) ∧ ∀ i k, w (δ i) (δ k) = w i k := by
  have eq : fibers e = fibers (σ.trans e) := by
    ext x y
    rw [fibers_iff,fibers_iff,Equiv.trans_apply,Equiv.trans_apply,← step_le_iff a,
      ← step_le_iff a,h]
  obtain ⟨δ,hδ⟩ := equiv_of_fibers eq
  refine ⟨δ,fun x => (hδ x).symm,?_⟩
  intro i k
  by_cases ne : i = k
  · rw [ne,(a.zero _ _).mpr rfl,(a.zero _ _).mpr rfl]
  obtain ⟨x,rfl⟩ := first_surjective e i
  obtain ⟨y,rfl⟩ := first_surjective e k
  have comp := h x y
  simp only [Equiv.trans_apply] at hδ
  rw [stepNumber,stepNumber,← hδ,← hδ,ite_eq_right (δ.injective.ne ne),
    ite_eq_right ne] at comp
  exact Nat.add_left_cancel comp

theorem Anchors.descend [Nonempty (Subsets Λ j)] (h : Anchors π (stepNumber e w) σ)
    (a : Numbering q xs w) (s : Exact π q (subsetAction Λ j) e ⊥)
    (hδ : ∀ x, (e (σ x)).1 = δ (e x).1) : Anchors q w δ := by
  intro d c i k l ik il kl
  obtain ⟨x,rfl⟩ := first_surjective e i
  obtain ⟨y,rfl⟩ := first_surjective e k
  obtain ⟨v,rfl⟩ := first_surjective e l
  obtain ⟨g,u,hx,hy,xu,yu,move⟩ := h _ (c.lift a e) x y v
    ((c.exactly a e _ _).mpr ik) ((c.exactly a e _ _).mpr il)
    (lt_of_not_ge (mt (c.atMost a e _ _).mp kl.not_ge))
  obtain ⟨r,p,_,send⟩ := s.forward g
  refine ⟨r,(e u).1,?_,?_,(c.exactly a e _ _).mp xu,(c.exactly a e _ _).mp yu,?_⟩
  · rw [← hδ,← send.first,hx]
  · rw [← hδ,← send.first,hy]
  rw [← hδ,← send.first]
  exact (c.atMost a e _ _).mp move

/-- The permutation induced on the copies of the same subset set. -/
theorem local_permutation {Y : Type} [Finite Y] (e : Ω ≃ I × Y)
    (hδ : ∀ x, (e (σ x)).1 = δ (e x).1) (i : I) :
    ∃ F : Perm Y, ∀ x, e (σ (e.symm (i,x))) = (δ i,F x) := by
  let f := fun x : Y => (e (σ (e.symm (i,x)))).2
  have h (x : Y) : e (σ (e.symm (i,x))) = (δ i,f x) := by
    refine Prod.ext ?_ rfl
    rw [hδ,e.apply_symm_apply]
  have inj : Function.Injective f := by
    intro x y eq
    have := (h x).trans ((congrArg (Prod.mk (δ i)) eq).trans (h y).symm)
    exact (Prod.mk.inj (e.symm.injective (σ.injective (e.injective this)))).2
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),h⟩

end ThreePlane.Exchange.Wreath
