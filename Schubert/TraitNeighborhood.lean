module

public import Schubert.BranchSolutionCount
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

variable {K : Type u} [Field K] [IsAlgClosed K] [IsProper f]

/-- Over an algebraically closed field, if every lift is étale then
the *entire* inverse image of a target neighborhood is finite étale. -/
theorem neighborhood (v : Spec ↧K ⟶ Y)
    (all : ∀ w : Spec ↧K ⟶ X, w ≫ f = v → w (closedPoint K) ∈ ProperOpen.etalePart f) :
    ∃ V : Y.Opens, v (closedPoint K) ∈ V ∧ Etale (f ∣_ V) ∧ V ≤ ProperOpen.finiteOpen f := by
  let U := ProperOpen.etalePart f
  let r := pullback.fst f v
  have incl : ∀ x : X, f x = v (closedPoint K) → x ∈ U := by
    intro x hx
    have mem : x ∈ Set.range r := by
      rw [show r = pullback.fst f v from rfl,Scheme.Pullback.range_fst]
      exact ⟨_,hx.symm⟩
    obtain ⟨z,rfl⟩ := mem
    by_contra hn
    have closed : IsClosed ((r ⁻¹' (U : Set X))ᶜ) :=
      (U.isOpen.preimage r.continuous).isClosed_compl
    have : CompactSpace ↥(pullback f v) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd f v)
    obtain ⟨p,hp,cl⟩ := closed.exists_closed_singleton ⟨z,hn⟩
    obtain ⟨s,hs⟩ := (pointEquivClosedPoint (pullback.snd f v)).surjective ⟨p,cl⟩
    have eq : s.val (closedPoint K) = p := congrArg Subtype.val hs
    apply hp
    change r p ∈ U
    rw [← eq]
    exact all (s.val ≫ pullback.fst f v) (by
      rw [Category.assoc,pullback.condition,← Category.assoc,s.property,Category.id_comp])
  let V : Y.Opens := ⟨(f '' (U : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have et := ProperOpen.etale_over f U V (ProperOpen.etale_part f) fun x h =>
    Classical.byContradiction (fun hn => h ⟨x,hn,rfl⟩)
  have qf : LocallyQuasiFinite (f ∣_ V) := by
    constructor
    intro U hu W hw i
    have he := (f ∣_ V).etale_appLE hu hw i
    algebraize [( (f ∣_ V).appLE U W i).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  refine ⟨V,?_,et,(ProperOpen.restrict_isFinite_iff f V).mp
    (IsFinite.of_isProper_of_locallyQuasiFinite _)⟩
  rintro ⟨x,hx,ex⟩
  exact hx (incl x ex)

end Schubert.Trait
