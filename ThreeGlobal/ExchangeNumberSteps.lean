module

public import ThreeGlobal.ExchangeNumberCut
public import ThreeGlobal.ExchangeOrderMoveStrict

/-!
# Consecutive numbers witnessed by one motion

Each comparison uses a single generator. Passing to a larger fiber
adds one internal number. A step beyond the cut in the smaller
problem can be lifted using one compatible mark at each endpoint.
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

variable {S : Set G} {d : Ω → Ω → ℤ}

/-- A strictly increasing comparison at the indicated index. -/
def NextAt (π : G →* Perm Ω) (d : Ω → Ω → ℤ) (S : Set G) (z : Ω → Ω → ℕ) (u : ℕ) : Prop :=
  ∃ g ∈ S, ∃ x y, π g x ≠ x ∧ π g y ≠ y ∧
    z x y = u ∧ z x (π g y) = u+1 ∧ d x y < d x (π g y)

def Steps (π : G →* Perm Ω) (d : Ω → Ω → ℤ) (S : Set G) (z : Ω → Ω → ℕ) (n : ℕ) : Prop :=
  ∀ u < n, NextAt π d S z u

theorem Exact.inner_steps [Fintype I] [Nonempty I] [Fintype Λ]
    (s : Exact π q (subsetAction Λ j) e ⊥) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (near : NearestEdges e d) (gen : Generates π S)
    (inv : ∀ g ∈ S, Function.Involutive (π g))
    (cmp : ∀ g ∈ S, ∃ σ : Ω → Prop, Comparison (π g) d σ) (w : I → I → ℕ) :
    Steps π d S (stepNumber e w) j := by
  obtain ⟨g,hg,i,h⟩ := s.order_step lo hi near gen inv cmp
  intro k lt
  obtain ⟨x,y,x₁,y₁,y₂,mx,my,a,b,t⟩ := h k lt
  refine ⟨g,hg,x,y,mx,my,?_,?_,t⟩
  · rw [stepNumber,ite_eq_left (x₁.trans y₁.symm)]
    exact a
  rw [stepNumber,ite_eq_left (x₁.trans y₂.symm)]
  exact b

/-- To cross the boundary take two disjoint subsets above a single
moving parent. All points there have the same sign. -/
theorem Exact.cross_step {q : G →* Perm I} [Fintype Λ]
    (s : Exact π q (subsetAction Λ j) e ⊥) (hi : 2*j ≤ Fintype.card Λ)
    (near : NearestEdges e d) (proj : ∀ g X, (e (π g X)).1 = q g (e X).1)
    (inv : ∀ g ∈ S, Function.Involutive (π g))
    (cmp : ∀ g ∈ S, ∃ σ : Ω → Prop, Comparison (π g) d σ)
    {g : G} (hg : g ∈ S) {i : I} (mi : q g i ≠ i) (one : w i (q g i) = 1) :
    NextAt π d S (stepNumber e w) j := by
  obtain ⟨A,B,ab⟩ := subset_intersection_occurs hi 0
  have count := card_sdiff_add_card_inter A.val B.val
  rw [ab,A.prop] at count
  let x := e.symm (i,A)
  let y := e.symm (i,B)
  have hx : (e x).1 = i := by simp [x]
  have hy : (e y).1 = i := by simp [y]
  have mv (u : Ω) (h : (e u).1 = i) : (e (π g u)).1 ≠ (e u).1 := by
    rwa [proj,h]
  have nv (u : Ω) (h : (e u).1 = i) : π g u ≠ u := fun eq => mv u h (congrArg (fun U => (e U).1) eq)
  obtain ⟨σ,c⟩ := cmp g hg
  have same := s.family_same near (inv g hg) c (hx.trans hy.symm) (mv x hx)
  refine ⟨g,hg,x,y,nv _ hx,nv _ hy,?_,?_,c.longer (inv g hg) (nv _ hx) (nv _ hy) same⟩
  · rw [stepNumber,ite_eq_left (hx.trans hy.symm),exchanges]
    simp only [x,y,e.apply_symm_apply]
    exact count
  rw [stepNumber,hx,proj,hy,ite_eq_right mi.symm,one]

end ThreePlane.Exchange.Wreath
