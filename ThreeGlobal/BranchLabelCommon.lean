module

public import ThreeGlobal.BranchLabelDifferent

/-!
# Constructing the two lifts from a height-one specialization
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]

open Branch
variable {V E : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra K V]
    [Field E] [Algebra K E] [Finite J]

/-- A valuation embeds in the chart ring in two ways, with identical
residue and the same base point, but different values of an algebraic
function. Every projection supporting both paths retains independence. -/
theorem common_projection [Infinite L] (S : Subalgebra K L)
    (i k : V →ₐ[K] S) (hi : Function.Injective i) (hk : Function.Injective k)
    (r : S →ₐ[K] L) (eq : ∀ v, r (i v) = r (k v))
    (x : J → S) (hx : AlgebraicIndependent K (S.val ∘ x))
    (b : I → MvPolynomial J K) (base : AlgebraicIndependent K (aeval (S.val ∘ x) ∘ b))
    (y : I → V) (a : aeval x ∘ b = i ∘ y) (e : i ∘ y = k ∘ y)
    (height : (entryIdeal K (r ∘ x)).height ≤ 1)
    (v : V) (hz : (i v).val ∈ coordField K (S.val ∘ x))
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (aeval (S.val ∘ x) ∘ b))) (i v).val)
    (ne : i v ≠ k v) {A : Type} (s : A → J)
    (hs : ∀ {T F : Type} [CommRing T] [Field F] [Algebra K T] [Algebra K F]
      (j ρ : T →ₐ[K] F), Supported b j ρ s) :
    AlgebraicIndependent K ((r ∘ x) ∘ s) := by
  obtain ⟨D,_,_,_,f,g,p,hf,hg,l,w,h⟩ := amalgamate i k hi hk r r eq
  obtain ⟨U,_,_,_,m,n,_⟩ := common_overfield K L (FractionRing D)
  let j := n.comp (IsScalarTower.toAlgHom K D (FractionRing D))
  have hj : Function.Injective j :=
    n.injective.comp (IsFractionRing.injective D (FractionRing D))
  let ρ := m.comp p
  have red : ρ ∘ (f ∘ x) = m ∘ (r ∘ x) := funext fun a => congrArg m (l (x a))
  have red' : ρ ∘ (g ∘ x) = m ∘ (r ∘ x) := funext fun a => congrArg m (w (x a))
  have ix := AlgebraicIndependent.of_comp S.val hx
  have ib : AlgebraicIndependent K (aeval x ∘ b) := by
    apply AlgebraicIndependent.of_comp S.val
    rwa [show S.val ∘ (aeval x ∘ b) = aeval (S.val ∘ x) ∘ b from
      funext fun z => (eval_comp x S.val (b z)).symm]
  have fbase : aeval (j ∘ f ∘ x) ∘ b = (j.comp f) ∘ (aeval x ∘ b) :=
    funext fun z => eval_comp x (j.comp f) (b z)
  have gbase : aeval (j ∘ g ∘ x) ∘ b = (j.comp g) ∘ (aeval x ∘ b) :=
    funext fun z => eval_comp x (j.comp g) (b z)
  have c : Collision b j ρ (f ∘ x) (g ∘ x) := by
    refine ⟨hj,ix.map (f := j.comp f) (hj.comp hf).injOn,
      ix.map (f := j.comp g) (hj.comp hg).injOn,?_,?_,?_,red.trans red'.symm,?_⟩
    · rw [fbase]
      exact ib.map (hj.comp hf).injOn
    · rw [fbase,gbase,a]
      funext t
      change j (f (i (y t))) = j (g (i (y t)))
      rw [h,show k (y t) = i (y t) from (congrFun e t).symm]
    · apply different S x b (j.comp f) (j.comp g) (hj.comp hf) (hj.comp hg) m hx
        (i v) hz ha
      exact fun bad => ne (hg ((hj bad).symm.trans (h v)))
    rw [red,entryIdeal_map]
    exact height
  have : Infinite U := Infinite.of_injective m m.injective
  have ind := c.projection (hs j ρ)
  rw [red] at ind
  exact AlgebraicIndependent.of_comp m ind

end Residual

end ThreePlane.Exchange
