module

public import Schubert.AffineChartRing
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Independent variables in a product of pivot charts

Each quotient chart enforces the identity on its pivots. For a tuple of
injective lists, the universal coefficient ring over k is a polynomial
ring in exactly the entries of every remaining column.
-/

noncomputable section
namespace Schubert.BaseVars
open CategoryTheory Atlas MvPolynomial

universe u
variable {α β ι : Type u} {n : ℕ} {c : ι → ℕ} {k : Type u} [Field k]

theorem pivot_injective (p : Fin n → α ⊕ β) [Nontrivial (chartRing p)] :
    Function.Injective p := by
  intro i j e
  by_contra h
  have eq : (Pi.single i 1 : Fin n → chartRing p) i = (Pi.single j 1 : Fin n → chartRing p) i := by
    rw [← chartVar_pivot p,← chartVar_pivot p,e]
  simp [h] at eq

abbrev Other (p : Fin n → α ⊕ β) := ↥(Set.range p)ᶜ

def matrix (p : Fin n → α ⊕ β) {R : Type u} [CommRing R]
    (w : Other p → Fin n → R) (j : α ⊕ β) : Fin n → R := by
  classical
  exact if h : j ∈ Set.range p then Pi.single h.choose 1 else w ⟨j,h⟩

theorem matrix_other (p : Fin n → α ⊕ β) {R : Type u} [CommRing R]
    (w : Other p → Fin n → R) (j : Other p) : matrix p w j = w j := by
  classical
  simp only [matrix,dite_eq_right (show j.val ∉ Set.range p from j.property)]

theorem matrix_pivot (p : Fin n → α ⊕ β) (hp : Function.Injective p)
    {R : Type u} [CommRing R] (w : Other p → Fin n → R) (i : Fin n) :
    matrix p w (p i) = Pi.single i 1 := by
  classical
  have h : p i ∈ Set.range p := ⟨i,rfl⟩
  rw [matrix,dite_eq_left h,hp h.choose_spec]

theorem chart_ext (p : Fin n → α ⊕ β) {R : CommRingCat.{u}}
    {f g : chartRing p ⟶ R}
    (e : ∀ j : Other p, ∀ t, f (chartVar p j t) = g (chartVar p j t)) : f = g := by
  have hp (u : chartRing p ⟶ R) (i : Fin n) :
      (fun t => u (chartVar p (p i) t)) = Pi.single i 1 := by
    rw [chartVar_pivot]
    funext j
    by_cases h : j = i <;> simp [h]
  apply (chartRing_evaluate p R (fun j t => g (chartVar p j t)) (hp g)).unique _ (fun _ _ => rfl)
  intro j t
  by_cases h : j ∈ Set.range p
  · obtain ⟨u,rfl⟩ := h
    exact congrFun ((hp f u).trans (hp g u).symm) t
  · exact e ⟨j,h⟩ t

variable (k) (p : ∀ i, Fin (c i) → α ⊕ β) (hp : ∀ i, Function.Injective (p i))

abbrev Idx := Σ i, Other (p i) × Fin (c i)

abbrev coeff : CommRingCat.{u} := ↧(MvPolynomial (Idx p) k)

def const : ↧k ⟶ coeff k p := CommRingCat.ofHom C

def vars (i : ι) (j : Other (p i)) (t : Fin (c i)) : coeff k p := X ⟨i,j,t⟩

def part (i : ι) : chartRing (p i) ⟶ coeff k p :=
  (chartRing_evaluate (p i) (coeff k p) _
    (matrix_pivot (p i) (hp i) (vars k p i))).choose

theorem part_apply (i : ι) (j : Other (p i)) (t : Fin (c i)) :
    part k p hp i (chartVar (p i) j t) = vars k p i j t := by
  have h := (chartRing_evaluate (p i) (coeff k p) _
    (matrix_pivot (p i) (hp i) (vars k p i))).choose_spec.1 j.val t
  rw [matrix_other] at h
  exact h

theorem universal (R : CommRingCat.{u}) (b : ↧k ⟶ R)
    (z : ∀ i, chartRing (p i) ⟶ R) :
    ∃! u : coeff k p ⟶ R, const k p ≫ u = b ∧ ∀ i, part k p hp i ≫ u = z i := by
  let w : Idx p → R := fun x => z x.1 (chartVar (p x.1) x.2.1 x.2.2)
  let e := eval₂Hom b.hom w
  let u : coeff k p ⟶ R := CommRingCat.ofHom e
  have hx (t : Idx p) : u (X t : MvPolynomial (Idx p) k) = w t := eval₂Hom_X' _ _ _
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · exact CommRingCat.hom_ext (RingHom.ext fun r => eval₂Hom_C _ _ _)
  · intro i
    apply chart_ext
    intro j t
    rw [CommRingCat.comp_apply,part_apply]
    exact hx ⟨i,j,t⟩
  · rintro g ⟨hg,hG⟩
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      exact (congrArg (fun φ => φ.hom r) hg).trans (eval₂Hom_C b.hom w r).symm
    · rintro ⟨i,j,t⟩
      have h := congrArg (fun φ => φ.hom (chartVar (p i) j t)) (hG i)
      change g (part k p hp i (chartVar (p i) j t)) = _ at h
      rw [part_apply] at h
      exact h.trans (hx ⟨i,j,t⟩).symm

end Schubert.BaseVars
