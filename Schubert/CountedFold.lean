module

public import Schubert.BranchSolutionCount
public import Schubert.FrameArcEquiv
public import Schubert.FrameArcGeneric
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

/-!
# A countable-field fold with the correct geometric sheet count
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open IsLocalRing
variable [CharZero k] [Countable k]     (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem fold_with_count [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a) (hd : 1 < sheetCount k α β a hk) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : CharZero L) (_ : Countable L)
      (z : SFrame L α β a), Survives k e z ∧
      ∀ (E : Type u) [Field E] [Algebra L E] [IsAlgClosed E],
        Nat.card {w : SFrame E α β a // forget w = mapTarget E (forget z)} + 1 =
          sheetCount k α β a hk := by
  classical
  obtain ⟨x,fx,_,_,g,_⟩ := branch_generic k hk hm pos cap total e
    ((degree_classification k hk hm pos cap total).2.2.mp hd)
  obtain ⟨q,hq,T,hz,_,hs,rfl⟩ := fx
  let L := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let z : SFrame L α β a := canonicalFrame k q
  have : Countable (MvPolynomial (SrcIdx α β a) k) := AddMonoidAlgebra.coeff_injective.countable
  have : Countable (MvPolynomial (SrcIdx α β a) k ⧸ q) :=
    (show Function.Surjective (Ideal.Quotient.mk q) from Ideal.Quotient.mk_surjective).countable
  let A := MvPolynomial (SrcIdx α β a) k ⧸ q
  let u : A × A → L := fun r => algebraMap A L r.1 / algebraMap A L r.2
  have su : Function.Surjective u := by
    intro x
    obtain ⟨b,c,_,eq⟩ := IsFractionRing.div_surjective A x
    exact ⟨(b,c),eq⟩
  let : Countable L := su.countable
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,z,hs,?_⟩
  intro E _ _ _
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  let φ : L →ₐ[k] E := { algebraMap L E with commutes' := fun _ => rfl }
  let B := mapInputs (algebraMap L E) T.1
  have hb : input k (a:=a) B (closedPoint E) = projection k α β a (point k T) := by
    rw [project_point]
    have nat : Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ input k (a:=a) T.1 =
        input k (a:=a) B := input_natural k φ T.1
    rw [← nat]
    exact congrArg (input k (a:=a) T.1) (Subsingleton.elim _ _)
  have hn := generic_drop k hk hm pos cap total B (hb.symm ▸ g) hd
  have hu : underlying B = planes (mapTarget E (forget z)) := by
    unfold B
    rw [← hz.inputs]
    exact input_extension _ _
  rw [Nat.card_congr (FrameArc.branch_equiv hs E),← hu]
  exact hn


end Schubert.Divisorial
