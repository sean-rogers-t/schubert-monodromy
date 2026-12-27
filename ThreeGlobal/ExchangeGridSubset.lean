module

public import ThreeGlobal.ExchangeGridDescend
public import ThreeGlobal.ExchangeJohnsonCorrect

/-!
# The corrected pair test forces the local action on letters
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

open Letters.Johnson

variable {σ : Perm Ω} {δ : Perm I}

theorem stepNumber_internal (e : Ω ≃ I × Subsets Λ j) (w : I → I → ℕ) (i : I)
    (A B : Subsets Λ j) :
    stepNumber e w (e.symm (i,A)) (e.symm (i,B)) = Johnson.dist A B := by
  simp only [stepNumber,exchanges,e.apply_symm_apply,ite_true,Johnson.dist]

theorem Anchors.local_letter [Fintype I] [Fintype Λ]
    (h : Anchors π (stepNumber e w) σ) (a : Numbering q xs w)
    (s : Exact π q (subsetAction Λ j) e ⊥)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (hz : ∀ x y, stepNumber e w (σ x) (σ y) = stepNumber e w x y)
    (i : I) (F : Perm (Subsets Λ j))
    (apply : ∀ x, e (σ (e.symm (i,x))) = (δ i,F x)) :
    ∃ ξ, F = subsetAction Λ j ξ := by
  have pres : Johnson.Preserves F := by
    intro A B
    have eq := hz (e.symm (i,A)) (e.symm (i,B))
    rw [stepNumber_internal,stepNumber,ite_eq_left (by rw [apply,apply])] at eq
    rw [exchanges,apply,apply] at eq
    exact eq
  apply Johnson.lift_corrected F lo hi pres
  intro two
  obtain ⟨A,B,D,ab,ad,bd⟩ := Johnson.corner two hi
  have num := Numbering.layer a lo hi s
  obtain ⟨g,u,ax,bx,au,bu,move⟩ := h 1 num.first_cut (e.symm (i,A))
    (e.symm (i,B)) (e.symm (i,D))
    ((stepNumber_internal e w i A B).trans ab)
    ((stepNumber_internal e w i A D).trans ad)
    (by rw [stepNumber_internal]; exact bd)
  obtain ⟨γ,p,_,hg⟩ := s.forward g
  let U := subsetAction Λ j (p (δ i)) * F
  have transport (C) :
      e (π g (σ (e.symm (i,C)))) = (q γ (δ i), U C) := by
    rw [hg.apply,apply]
    rfl
  have ca := transport A
  have cb := transport B
  rw [ax,e.apply_symm_apply] at ca
  rw [bx,e.apply_symm_apply] at cb
  have fix := (Prod.mk.inj ca).1
  have tu := (step_le_iff a e _ _).mp (au.le.trans lo)
  rw [e.apply_symm_apply] at tu
  obtain ⟨⟨k,C⟩,rfl⟩ := e.symm.surjective u
  rw [e.apply_symm_apply] at tu
  change i = k at tu
  subst k
  rw [stepNumber_internal] at au bu
  refine ⟨p (δ i),A,B,C,(Prod.mk.inj ca).2.symm,(Prod.mk.inj cb).2.symm,ab,au,bu,?_⟩
  have eq := transport C
  rw [← fix] at eq
  rw [e.eq_symm_apply.mpr eq,stepNumber_internal] at move
  exact move

end ThreePlane.Exchange.Wreath
