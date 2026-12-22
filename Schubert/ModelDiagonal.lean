module

public import Schubert.Represented
public import Schubert.EqualityIdeal
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section

/-! # Separatedness of the represented marked incidence projection

On each affine test over the fiber product, an ideal detects equality of
the two represented configurations after any base change. Its quotient
has the same underlying image as the pulled back diagonal. Diagonals of
schemes are immersions, so this also gives a closed immersion globally.
-/
noncomputable section
namespace Schubert.Global
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem closed_of_affine_tests (Z : Scheme.{u}) (T : Set Z)
    (test : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ Z), IsClosed (a ⁻¹' T)) :
    IsClosed T := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨i,w,rfl⟩ := Z.affineCover.exists_eq x
  let g := Z.affineCover.f i
  exact ⟨g '' (g ⁻¹' T)ᶜ, by rintro _ ⟨z,hz,rfl⟩; exact hz,
    g.isOpenEmbedding.isOpenMap _ (test _ g).isOpen_compl, w, hx, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closed_diagonal_test (f : X ⟶ Y) (R : CommRingCat.{u})
    (a : Spec R ⟶ pullback f f) (I : Ideal R)
    (test : ∀ (S : CommRingCat.{u}) (φ : R ⟶ S), I ≤ RingHom.ker φ.hom ↔
      Spec.map φ ≫ a ≫ pullback.fst f f = Spec.map φ ≫ a ≫ pullback.snd f f) :
    IsClosed (a ⁻¹' Set.range (pullback.diagonal f)) := by
  let q : R ⟶ CommRingCat.of (R ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hc : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I:=I))
  suffices a ⁻¹' Set.range (pullback.diagonal f) = Set.range (Spec.map q) by
    rw [this]
    exact (Spec.map q).isClosedEmbedding.isClosed_range
  apply Set.Subset.antisymm
  · rw [← Scheme.Pullback.range_fst]
    rintro _ ⟨p,rfl⟩
    let Z := pullback a (pullback.diagonal f)
    have fac (S : CommRingCat.{u}) (h : Spec S ⟶ Z) :
        ∃ t : Spec S ⟶ Spec (CommRingCat.of (R ⧸ I)),
          t ≫ Spec.map q = h ≫ pullback.fst a (pullback.diagonal f) := by
      obtain ⟨φ,hφ⟩ := Spec.map_surjective (h ≫ pullback.fst a (pullback.diagonal f))
      have he : I ≤ RingHom.ker φ.hom := by
        apply (test S φ).mpr
        rw [hφ,Category.assoc,Category.assoc,pullback.condition_assoc,
          pullback.condition_assoc,pullback.diagonal_fst,pullback.diagonal_snd]
      let ψ : CommRingCat.of (R ⧸ I) ⟶ S :=
        CommRingCat.ofHom (Ideal.Quotient.lift I φ.hom (fun _ hx => he hx))
      have eq : q ≫ ψ = φ := by ext x; rfl
      exact ⟨Spec.map ψ,by rw [← Spec.map_comp, eq,hφ]⟩
    obtain ⟨i,w,rfl⟩ := Z.affineCover.exists_eq p
    obtain ⟨t,eq⟩ := fac _ (Z.affineCover.f i)
    exact ⟨t w,by rw [← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply]; rfl⟩
  · rintro _ ⟨x,rfl⟩
    have eq := (test _ q).mp (by
      intro r hr
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hr))
    have lift : (Spec.map q ≫ a ≫ pullback.fst f f) ≫ pullback.diagonal f =
        Spec.map q ≫ a := by
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.diagonal_fst,Category.comp_id,Category.assoc]
      · rw [Category.assoc,pullback.diagonal_snd,Category.comp_id,Category.assoc,eq]
    exact ⟨(Spec.map q ≫ a ≫ pullback.fst f f) x,
      by rw [← Scheme.Hom.comp_apply,lift,Scheme.Hom.comp_apply]⟩

/-- A uniform affine equation criterion for a separated morphism. -/
theorem separated_of_equality_ideal (f : X ⟶ Y)
    (test : ∀ (R : CommRingCat.{u}) (a b : Spec R ⟶ X),
      ∃ I : Ideal R, ∀ (S : CommRingCat.{u}) (φ : R ⟶ S),
        I ≤ RingHom.ker φ.hom ↔ Spec.map φ ≫ a = Spec.map φ ≫ b) :
    IsSeparated f := by
  refine ⟨IsClosedImmersion.of_isPreimmersion _ ?_⟩
  apply closed_of_affine_tests
  intro R a
  obtain ⟨I,hI⟩ := test R (a ≫ pullback.fst f f) (a ≫ pullback.snd f f)
  exact closed_diagonal_test f R a I hI

namespace Model

variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ} (D : Model α β c)

/-- The equality equations on arbitrary affine tests make the source separated. -/
theorem source_separated : D.X.IsSeparated := by
  constructor
  apply separated_of_equality_ideal
  intro R a b
  refine ⟨totalEqualityIdeal (D.source R a) (D.source R b),?_⟩
  intro S φ
  rw [totalEqualityIdeal_iff, ← D.source_nat, ← D.source_nat, Equiv.apply_eq_iff_eq]

/-- The target is separated for the same reason using the input-plane equations. -/
theorem target_separated : D.Y.IsSeparated := by
  constructor
  apply separated_of_equality_ideal
  intro R a b
  refine ⟨inputEqualityIdeal (D.target R a) (D.target R b),?_⟩
  intro S φ
  rw [inputEqualityIdeal_iff, ← D.target_nat, ← D.target_nat, Equiv.apply_eq_iff_eq]

/-- The marked incidence projection is separated in any representing model. -/
theorem proj_separated : IsSeparated D.proj := by
  have := D.source_separated
  infer_instance

/-- In particular quasi-separatedness requires no additional hypothesis. -/
theorem proj_quasiSeparated : QuasiSeparated D.proj := by
  have := D.proj_separated
  infer_instance

end Model
end Schubert.Global
