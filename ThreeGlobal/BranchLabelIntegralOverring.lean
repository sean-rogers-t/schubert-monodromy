module

public import ThreeGlobal.BranchArrowFrame
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# A single dominating valuation for all extra coordinates

The valuation of the algebraic part need not compare all elements
of the ambient field. Extend the local embedding by domination and
restrict the resulting residue homomorphism to any chosen coordinate
algebra. Its kernel has the required contraction.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

variable {K L E V : Type} [Field K] [Field L] [Field E] [CommRing V]
    [Algebra K L] [Algebra K V] [Algebra K E]

structure Dominates (j : V →ₐ[K] L) (W : Subalgebra K L) : Prop where
  mem : ∀ z, j z ∈ W
  loc : IsLocalHom (j.codRestrict W mem)
  cmp : Compares L W.val.toRingHom

theorem dominating [IsLocalRing V] (j : V →ₐ[K] L) (hj : Function.Injective j) :
    ∃ W : Subalgebra K L, IsLocalRing W ∧ Dominates j W := by
  obtain ⟨B,le⟩ := (LocalSubring.range j.toRingHom).exists_le_valuationSubring
  let W : Subalgebra K L :=
    ⟨B.toSubring.toSubsemiring,fun c => le.1 ⟨algebraMap K V c,j.commutes c⟩⟩
  have mem (z : V) : j z ∈ W := le.1 ⟨z,rfl⟩
  refine ⟨W,B.isLocalRing,mem,⟨fun z hz => ?_⟩,fun x _ => ?_⟩
  · let e := AlgEquiv.ofInjective j hj
    have unit : IsUnit (e z) := le.2.map_nonunit (e z) hz
    simpa only [AlgEquiv.symm_apply_apply] using unit.map e.symm
  exact (B.mem_or_inv_mem x).imp (fun h => ⟨⟨x,h⟩,rfl⟩) (fun h => ⟨⟨x⁻¹,h⟩,rfl⟩)

variable {j : V →ₐ[K] L} {W : Subalgebra K L}

theorem Dominates.prime [IsLocalRing W] (h : Dominates j W)
    (ρ : V →ₐ[K] E) [IsLocalHom ρ] {S : Subalgebra K L} (le : S ≤ W)
    (sub : ∀ z, j z ∈ S) :
    ∃ P : Ideal S, P.IsPrime ∧
      Ideal.comap (j.codRestrict S sub).toRingHom P = ρ.toRingHom.ker := by
  let w := (IsLocalRing.residue W).comp (Subalgebra.inclusion le).toRingHom
  refine ⟨w.ker,RingHom.ker_isPrime _,?_⟩
  ext z
  change IsLocalRing.residue W (j.codRestrict W h.mem z) = 0 ↔ ρ z = 0
  have := h.loc
  rw [← not_iff_not]
  change IsLocalRing.residue W (j.codRestrict W h.mem z) ≠ 0 ↔ ρ z ≠ 0
  rw [← isUnit_iff_ne_zero,← isUnit_iff_ne_zero,
    isUnit_map_iff,isUnit_map_iff,isUnit_map_iff]

end ThreePlane.Exchange.Branch
