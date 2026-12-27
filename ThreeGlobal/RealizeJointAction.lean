module

public import ThreeGlobal.RealizeProjected

/-!
# Joint independence for individual projected Schubert actions

With the new columns algebraically independent over the algebraically
closed outer constants, suppose the individual permutation images on
the projected solutions are the prescribed full towers. Then the
joint image is the whole direct product. The theorem needs no
hypotheses on rational descent or branch loci.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath ThreePlane.Frame

variable {K L F ι κ Y J I P : Type} [Field K] [Field L] [Field F] [Algebra F L]
  [CharZero K] [CharZero F] [CharZero L] [Infinite K] [IsAlgClosed K] [IsAlgClosure F L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype I] [Group P] {d : ℕ}
  [Algebra (ParameterRing K ι κ d) F] [IsFractionRing (ParameterRing K ι κ d) F]
  {A : I → Submodule K (Vector K d)} {M : Submodule K (Vector K d)}
  {steps : ι → J → Set κ} {lower : ι → J → ℕ} {k : ℕ}
  {f : I → (L ≃ₐ[F] L) →* P} {α : P →* Perm Y}

abbrev projectedPoints (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra (ParameterRing K ι κ d) F] (A M : Submodule K (Vector K d))
    (steps : ι → J → Set κ) (lower : ι → J → ℕ) (k : ℕ) :=
  ProjectedSet (genericMap (ParameterRing K ι κ d) F L) A M steps lower k

theorem independent_projected (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i)) (small : Fintype.card κ < d)
    (apart : ∀ i j, i ≠ j → ¬ A j ≤ A i ⊔ M)
    (e : ∀ i, Y ≃ projectedPoints F L (A i) M steps lower k)
    (move : ∀ i (g : L ≃ₐ[F] L) y, (e i (α (f i g) y)).val = conjugatePlane g (e i y).val) :
    Function.Surjective (tuple f) := by
  have : Finite Y := full.finite
  have : IsGalois F L := IsAlgClosure.isGalois _ _
  refine independent_of_reads (A := fun i _ => A i) (S := fun i _ => A i ⊔ M)
    (ι := ι) full faith onto small (fun i j ne _ => apart i j ne)
    (fun i => observe_injective (e i)) (fun i g => reads_of_conjugate _ g (move i g)) ?_
  intro i h v φ hz ha t
  obtain ⟨τ,ht⟩ := lift_exists F L (shear_nil (κ := κ) h v φ hz) t
  let σ : L ≃ₐ[ℚ] L := AlgEquiv.ofCommutes τ (fun c => map_ratCast τ c)
  obtain ⟨r,hr⟩ := reads_exists (e i) σ ht.const (ht.projection (σ := σ) hz ha)
  exact ⟨τ,r,ht,hr⟩

end ThreePlane.Exchange.Realize
