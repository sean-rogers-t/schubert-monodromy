module

public import Schubert.PenFlag

@[expose] public section

/-!
# Flags with all remaining inputs fixed

The flag parameter remembers subspaces in the ambient space. It forgets
the choices of bases and the parameter on the projective line.
-/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic Module MvPolynomial

/-- The pair of nested subspaces defining the pencil, together with
one actual input plane at every other position. -/
@[ext] structure Flag (K α β : Type) [Field K] [Fintype β] {ι : Type}
    (a : ι → ℕ) (i : ι) where
  lo : Submodule K (Ambient K α β)
  hi : Submodule K (Ambient K α β)
  fixed : {j // j ≠ i} → Submodule K (Ambient K α β)
  dim_lo : finrank K lo = Fintype.card β - a i
  dim_hi : finrank K hi = Fintype.card β - a i + 2
  lt : lo < hi
  dim_fixed : ∀ j, finrank K (fixed j) = 1 + (Fintype.card β - a j.val)

variable {α β ι K : Type} [Field K] [Fintype β] {a : ι → ℕ}
    (i : ι) (x v : TgtIdx α β a → K) (h : Adapted i x v)

/-- Forget the frames, retaining their flag and all the constant planes. -/
def flagOf : Flag K α β a i where
  lo := LinearMap.range (tail (extended x v i))
  hi := LinearMap.range (extended x v i)
  fixed j := planes ((tEquiv (a:=a)).symm x) j.val
  dim_lo := by
    rw [LinearMap.finrank_range_of_inj (tail_injective h.1),finrank_pi,Fintype.card_fin]
  dim_hi := by
    rw [LinearMap.finrank_range_of_inj h.1,finrank_prod,finrank_prod,finrank_self,
      finrank_pi,Fintype.card_fin]
    omega
  lt := by
    apply lt_of_le_of_ne
    · rintro _ ⟨w,rfl⟩
      exact ⟨(0,0,w),rfl⟩
    · intro e
      have eq := congrArg (fun P : Submodule K (Ambient K α β) => finrank K P) e
      rw [LinearMap.finrank_range_of_inj (tail_injective h.1),LinearMap.finrank_range_of_inj h.1,
        finrank_prod,finrank_prod,finrank_self] at eq
      omega
  dim_fixed j := by
    rw [planes,LinearMap.finrank_range_of_inj (h.2 j.val j.property),
      finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]

/-- Polynomial openness tested on the entire space of adapted frames.
Each representative has a principal neighborhood in the inverse image. -/
def OpenFlags {i : ι} (U : Set (Flag K α β a i)) : Prop :=
  ∀ (x v : TgtIdx α β a → K) (h : Adapted i x v), flagOf i x v h ∈ U →
    ∃ p : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) K, aeval (Sum.elim x v) p ≠ 0 ∧
      ∀ (x' v' : TgtIdx α β a → K) (h' : Adapted i x' v'), aeval (Sum.elim x' v') p ≠ 0 →
        flagOf i x' v' h' ∈ U

variable [DecidablePred (slots α β a i)]

include h in
theorem flagOf_fixed (t : Option K) (j : {j // j ≠ i}) :
    planes (family i x v t) j.val = (flagOf i x v h).fixed j := by
  rw [planes,family_fixed i x v t _ j.property,family_zero]
  rfl

include h in
theorem flagOf_range [Fintype α] :
    Set.range (fun t => planes (family i x v t) i) =
      {L | (flagOf i x v h).lo < L ∧ L < (flagOf i x v h).hi} :=
  (flag_interval h.1 (family_apply i x v)).2.2.2.2

end Schubert.PenFlag
