module

public import Schubert.FiberStalkFaithful
public import Schubert.FiberStalkRelative

@[expose] public section

/-!
# Descent of the kernel of a fiber stalk after arbitrary field extension

The base point need not be rational over the test field in the original
scheme. We use a faithfully flat local test on the stalk quotient over
its target residue field, and factor the test through the geometric fiber.
-/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stalk Double

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K]
    (x : Spec ↧K ⟶ X) (f : X ⟶ Y)

theorem quotient_test :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T)
      (r : ring x →+* T) (j : K →+* T) (π : T →+* K),
      IsLocalHom π ∧ RingHom.ker r = kerFiber x f ∧ π.comp r = res x ∧
      π.comp j = RingHom.id K ∧ r.comp (localMap x f) = j.comp (res (x ≫ f)) := by
  let B := ring (x ≫ f)
  let A := Quotient x f
  let k := ResidueField B
  let t := (toQuotient x f).comp (localMap x f)
  have zero (a : B) (ha : a ∈ maximalIdeal B) : t a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (localMap x f) ha)
  let b : k →+* A := Ideal.Quotient.lift (maximalIdeal B) t zero
  let : Algebra k A := b.toAlgebra
  let : Algebra k K := (ResidueField.lift (res (x ≫ f))).toAlgebra
  let ρ : A →ₐ[k] K := { quotientRes x f with
    commutes' := by
      intro c
      obtain ⟨a,rfl⟩ := residue_surjective (R:=B) c
      exact RingHom.congr_fun (res_eq x f) a }
  have : IsLocalHom ρ.toRingHom := quotientRes_local x f
  obtain ⟨T,_,_,i,j,π,hπ,inj,e₁,e₂,e₃⟩ := faithful_test ρ
  refine ⟨T,inferInstance,inferInstance,i.comp (toQuotient x f),j,π,hπ,?_,?_,e₂,?_⟩
  · ext a
    change i (toQuotient x f a) = 0 ↔ _
    rw [← map_zero i,inj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  · rw [← RingHom.comp_assoc,e₁]
    exact Ideal.Quotient.lift_comp_mk _ _ _
  · exact RingHom.ext fun a => RingHom.congr_fun e₃ (residue B a)

variable {P : Scheme.{u}} {g : P ⟶ X} {π : P ⟶ Spec ↧K}
    (H : IsPullback g π f (x ≫ f)) (q : Spec ↧K ⟶ P)
    (qx : q ≫ g = x) (qπ : q ≫ π = 𝟙 _)

include H qx qπ in
/-- The canonical map to the stalk of the geometric fiber has precisely
the extended target maximal ideal as kernel. -/
theorem kernel_to_geometric :
    ∃ r : ring x →+* ring q, RingHom.ker r = kerFiber x f ∧
      (res q).comp r = res x ∧
      Spec.map (CommRingCat.ofHom r) ≫ spec x = spec q ≫ g := by
  obtain ⟨r,hr,rr⟩ := factor_stalk x (res q) (spec q ≫ g)
    (by rw [← Category.assoc,show Spec.map (CommRingCat.ofHom (res q)) ≫ spec q = _ from spec_point q,qx])
  refine ⟨r,le_antisymm ?_ ?_,rr,hr⟩
  · obtain ⟨T,_,_,s,j,σ,hσ,hker,sx,sj,sq⟩ := quotient_test x f
    let S := Spec.map (CommRingCat.ofHom s)
    let J := Spec.map (CommRingCat.ofHom j)
    have comm : (S ≫ spec x) ≫ f = J ≫ x ≫ f := by
      rw [Category.assoc]
      exact (comp_iff x f _ _).mpr sq
    let u := H.lift (S ≫ spec x) J comm
    have ug : u ≫ g = S ≫ spec x := H.lift_fst _ _ _
    have ub : u ≫ π = J := H.lift_snd _ _ _
    have center : Spec.map (CommRingCat.ofHom σ) ≫ u = q := by
      apply H.hom_ext
      · rw [Category.assoc,ug,qx]
        dsimp only [S]
        rw [← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,sx]
        exact spec_point x
      · rw [Category.assoc,ub,qπ]
        dsimp only [J]
        rw [← Spec.map_comp,← Spec.map_id,Spec.map_inj]
        exact CommRingCat.hom_ext sj
    obtain ⟨d,hd,-⟩ := factor_stalk q σ u center
    have eq : d.comp r = s := by
      have eq : Spec.map (CommRingCat.ofHom (d.comp r)) = S := by
        rw [← cancel_mono (spec x),CommRingCat.ofHom_comp,Spec.map_comp_assoc,hr,← Category.assoc,hd,ug]
      exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp eq)
    rw [← hker,← eq]
    intro a ha
    change d (r a) = 0
    rw [show r a = 0 from ha,map_zero]
  · apply kills_fiber x f r (Spec.preimage (spec q ≫ π)).hom
    rw [← comp_iff,← Category.assoc,hr,Category.assoc,H.toCommSq.w,← Category.assoc]
    exact congrArg (· ≫ x ≫ f) (Spec.map_preimage _).symm

end Schubert.FiberStalk
