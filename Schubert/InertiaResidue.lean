module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! # Geometric points with a prescribed prime kernel -/

noncomputable section
namespace Schubert.Inertia

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
  [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
  (Ω : Type*) [Field Ω] [Algebra R Ω] [Algebra p.ResidueField Ω]
  [IsScalarTower R p.ResidueField Ω]

/-- The possible lifts of a field point having kernel `q` are precisely
the embeddings of the residue field over the base residue field. -/
def residueEquiv :
    (q.ResidueField →ₐ[p.ResidueField] Ω) ≃
      {f : S →ₐ[R] Ω // f.toRingHom.ker = q} := by
  let res (g : q.ResidueField →ₐ[p.ResidueField] Ω) : S →ₐ[R] Ω :=
    (g.restrictScalars R).comp (IsScalarTower.toAlgHom R S q.ResidueField)
  have ker (g : q.ResidueField →ₐ[p.ResidueField] Ω) : (res g).toRingHom.ker = q := by
    ext x
    change g (algebraMap S q.ResidueField x) = 0 ↔ x ∈ q
    rw [map_eq_zero_iff g g.injective,Ideal.algebraMap_residueField_eq_zero]
  refine Equiv.ofBijective (fun g => ⟨res g,ker g⟩) ⟨?_,?_⟩
  · intro g h e
    have e' : g.toRingHom = h.toRingHom :=
      Ideal.ResidueField.ringHom_ext (congrArg (fun f => AlgHom.toRingHom f)
        (show res g = res h from congrArg Subtype.val e))
    exact AlgHom.ext fun x => DFunLike.congr_fun e' x
  · rintro ⟨f,hf⟩
    have unit : q.primeCompl ≤ Submonoid.comap f (IsUnit.submonoid Ω) := by
      intro x hx
      change x ∉ q at hx
      change IsUnit (f x)
      rw [hf.symm] at hx
      exact isUnit_iff_ne_zero.mpr hx
    let g := Ideal.ResidueField.liftₐ q f hf.ge unit
    have comm : g.toRingHom.comp (algebraMap p.ResidueField q.ResidueField) =
        algebraMap p.ResidueField Ω := by
      apply Ideal.ResidueField.ringHom_ext
      ext x
      change g (algebraMap p.ResidueField q.ResidueField (algebraMap R p.ResidueField x)) =
        algebraMap p.ResidueField Ω (algebraMap R p.ResidueField x)
      rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,g.commutes]
    let t : q.ResidueField →ₐ[p.ResidueField] Ω :=
      { g.toRingHom with commutes' := fun x => DFunLike.congr_fun comm x }
    exact ⟨t,Subtype.ext (AlgHom.ext fun x =>
      Ideal.ResidueField.liftₐ_algebraMap q f hf.ge unit x)⟩

end Schubert.Inertia
