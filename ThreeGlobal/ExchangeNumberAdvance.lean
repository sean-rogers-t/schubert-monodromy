module

public import ThreeGlobal.ExchangeNumberSteps

/-!
# Lifting a strict step above the bottom layer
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

variable {q : G →* Perm I} {ρ : G →* Perm Ψ} {v : Ψ → I} {y : Ψ → Ψ → ℕ}
    {g : G} {S : Set G} {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}

/-- A step that starts at the last internal orbit in the smaller
problem must finish at the first nonzero orbit of its quotient. -/
theorem CutNumber.boundary {a : ℕ} (c : CutNumber y v a w)
    (eq : ∀ g X, v (ρ g X) = q g (v X))
    (n : NextAt ρ d' S y a) :
    ∃ g ∈ S, ∃ i, q g i ≠ i ∧ w i (q g i) = 1 := by
  obtain ⟨g,hg,X,Y,_,_,u,r,_⟩ := n
  have same := (c.same X Y).mp u.le
  have diff : v X ≠ v (ρ g Y) := by
    intro h
    have := (c.same _ _).mpr h
    omega
  rw [c.across X (ρ g Y) diff,same,eq] at r
  rw [same,eq] at diff
  exact ⟨g,hg,_,diff.symm,Nat.add_left_cancel r⟩

/-- Every comparison strictly beyond the cut moves both parents. -/
theorem CutNumber.external {a u : ℕ} (c : CutNumber y v a w)
    (prev : Numbering q xs w) (eq : ∀ g X, v (ρ g X) = q g (v X))
    (n : NextAt ρ d' S y u) (hu : a < u) :
    ∃ g ∈ S, ∃ X Y, ρ g X ≠ X ∧ ρ g Y ≠ Y ∧
      q g (v X) ≠ v X ∧ q g (v Y) ≠ v Y ∧
      v X ≠ v Y ∧ v X ≠ q g (v Y) ∧
      a + w (v X) (v Y) = u ∧ a + w (v X) (q g (v Y)) = u+1 ∧
      d' X Y < d' X (ρ g Y) := by
  obtain ⟨g,hg,X,Y,m,n,h,k,t⟩ := n
  have l : v X ≠ v Y := mt (c.same _ _).mpr (by omega)
  have r : v X ≠ v (ρ g Y) := mt (c.same _ _).mpr (by omega)
  rw [c.across _ _ l] at h
  rw [c.across _ _ r,eq] at k
  rw [eq] at r
  refine ⟨g,hg,X,Y,m,n,?_,?_,l,r,h,k,t⟩
  · intro fix
    have z := prev.invariant g (v X) (v Y)
    rw [fix] at z
    omega
  intro fix
  rw [fix] at k
  omega

theorem CutNumber.lift [Fintype I] [Fintype Λ]
    (c : CutNumber y v (j-1) w) (prev : Numbering q xs w)
    (s : Exact π q (subsetAction Λ j) e ⊥) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (eq : ∀ g X, v (ρ g X) = q g (v X)) (proj : ∀ g X, (e (π g X)).1 = q g (e X).1)
    (near : NearestEdges e d) (gen : Generates π S)
    (inv : ∀ g ∈ S, Function.Involutive (π g))
    (cmp : ∀ g ∈ S, ∃ σ : Ω → Prop, Comparison (π g) d σ)
    (lift : ∀ g ∈ S, ∀ U V, ρ g U ≠ U → ρ g V ≠ V →
      q g (v U) ≠ v U → q g (v V) ≠ v V →
      d' U V < d' U (ρ g V) →
      ∃ X Y, (e X).1 = v U ∧ (e Y).1 = v V ∧
        π g X ≠ X ∧ π g Y ≠ Y ∧ d X Y < d X (π g Y))
    (steps : Steps ρ d' S y (j-1 + offDiagonal xs)) :
    Steps π d S (stepNumber e w) (j + offDiagonal xs) := by
  have := prev.tower.full.nonempty
  intro k bound
  rcases lt_trichotomy k j with lt|rfl|gt
  · exact s.inner_steps lo hi near gen inv cmp w _ lt
  · obtain ⟨g,hg,i,mi,one⟩ := c.boundary eq (steps _ (by omega))
    exact s.cross_step hi near proj inv cmp hg mi one
  obtain ⟨g,hg,U,V,mu,mv,iu,iv,dif,nxt,b,a,t⟩ :=
    c.external prev eq (steps (k-1) (by omega)) (by omega)
  obtain ⟨X,Y,hx,hy,mx,my,u⟩ := lift g hg U V mu mv iu iv t
  refine ⟨g,hg,X,Y,mx,my,?_,?_,u⟩
  · rw [stepNumber,hx,hy,ite_eq_right dif]
    omega
  rw [stepNumber,hx,proj,hy,ite_eq_right nxt]
  omega

end ThreePlane.Exchange.Wreath
