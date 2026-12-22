module

public import Schubert.FoldHeight
public import Schubert.FoldSpecialize
public import Schubert.BranchDivisors
public import Schubert.MixedFold

@[expose] public section

/-!
# Constructing a branch point without assuming a degree or purity theorem

A witness need not itself be geometrically finite. We pass to a generic
point of a Jacobian factor through it. The quadratic obstruction is open,
making this new point algebraic over its target. Principal elimination
then gives finiteness of every chart in the entire marked fiber.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

variable [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem Good.of_principal {T : Data K α β a} {z : SFrame K α β a}
    (hz : AtFrame T z) (p : Elimination.Principal k (values z)) : Good k T := by
  rw [Good,project_point,← hz.inputs]
  change (input k (a := a) _ ≫ down k α β a) (IsLocalRing.closedPoint K) ∈
    (problem α β a).finiteLocus
  rw [input_down]
  exact Elimination.in_finite_open hk hm cap total _ hz.full p

include hk hm cap total in
theorem branch_of_test [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a) {T : Data K α β a} {z : SFrame K α β a}
    (hz : AtFrame T z) (prime : Derivative.GenericDivisor k (entries z))
    (det : aeval (entries z) (jacobian k (Extra α β a) e) = 0)
    (cert : ∃ b, Fold.test e z b ≠ 0) : (branchSet k α β a).Nonempty := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have g := Good.of_principal k hk hm cap total hz
    (Fold.principal e prime ((Fold.determinant e k z).symm.trans det) cert)
  rw [← image_eq_branch]
  exact ⟨_,point k T,(ramification_point k hk cap total T).mpr
    ⟨g,(g.jacobian_iff (Nat.add_pos_left hk _) hz e).mpr det⟩,rfl⟩

include hk hm cap total in
set_option maxHeartbeats 800000 in
theorem branch_of_witness (z : SFrame k α β a)
    (hwit : Fold.Witness a z.2.1 z.2.2.2 z.2.2.1) :
    (branchSet k α β a).Nonempty := by
  classical
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨det,cert⟩ := Fold.cert e z hwit
  obtain ⟨q,hq,ht,hbq,R,_,_,_,x,ρ,φ,hρ,hu,hφ⟩ := Elimination.equation_axes k
    (entries z) _ (Witness.jacobian_ne_zero k e hk hm cap total)
    ((Fold.determinant e k z).trans det)
  let w : SFrame R α β a := (sEquiv (a := a)).symm x
  have red : sourceMap ρ.toRingHom w = z := by
    apply entries_injective
    unfold w
    rw [entries_map]
    exact funext hρ
  have gen : sourceMap φ.toRingHom w = canonicalFrame k q := by
    apply entries_injective
    unfold w canonicalFrame
    rw [entries_map,entries_unflatten]
    exact funext hφ
  have inj := frame_inj z hwit.1 hwit.2.1
  obtain ⟨D,hD⟩ := graph_family hk ρ.toRingHom hu w (red.symm ▸ inj)
  have hg := hD _ φ.toRingHom
  have hc := Fold.test_open e ρ φ.toRingHom hu w (red.symm ▸ cert)
  rw [gen] at hg hc
  refine branch_of_test k hk hm cap total e hg ?_ ?_ hc
  · unfold canonicalFrame
    rw [entries_unflatten]
    exact Derivative.genericPoint q ht
  · unfold canonicalFrame
    rw [entries_unflatten]
    rw [← Derivative.ker_genericCoords q] at hbq
    exact hbq

include hk hm pos cap total in
theorem branch_nonempty (large : ¬ Boundary.Small (Fintype.card α) (Fintype.card β) a) :
    (branchSet k α β a).Nonempty := by
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨v,B,C,h⟩ := Fold.mixed_witness k α β hk pos cap total large
  exact branch_of_witness k hk hm cap total ((0,0),v,C,B) h


end Schubert.Divisorial
