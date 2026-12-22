module

public import Schubert.PenFlagInterval
public import Schubert.PenFlagRank

@[expose] public section

/-!
# Generic one-input pencils on the Grassmannian

A generic pair of coefficient tuples gives independent frames even at
infinity. Their images in the Grassmannians are constant except in the
chosen input, where they run once through a complete pencil.
-/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic Module MvPolynomial

variable {α β ι K : Type} [Fintype β] [Field K] {a : ι → ℕ}

/-- An adapted frame consists of a basis of the larger flag member
whose last columns span the smaller member, and frames of the fixed
inputs. All direction entries outside the moving column are ignored. -/
def Adapted (i : ι) (x v : TgtIdx α β a → K) : Prop :=
  Function.Injective (extended x v i) ∧
    ∀ j, j ≠ i → Function.Injective (frame ((tEquiv (a:=a)).symm x) j)

theorem adapted_of_extended (i : ι) {x v : TgtIdx α β a → K}
    (h : ∀ j, Function.Injective (extended x v j)) : Adapted i x v := by
  refine ⟨h i,?_⟩
  rintro j _ ⟨c,w⟩ ⟨d,z⟩ eq
  have e : extended x v j (0,c,w) = extended x v j (0,d,z) := by
    rw [extended_apply,extended_apply,eq]
  exact congrArg Prod.snd (h j e)

variable [Fintype α] (i : ι) [DecidablePred (slots α β a i)]

theorem pencil_of_adapted {x v : TgtIdx α β a → K} (h : Adapted i x v) :
    IsPencil a i (family i x v) := by
  have he := family_apply i x v
  refine ⟨?_,family_fixed i x v,?_⟩
  · intro t j
    by_cases eq : j = i
    · subst j
      exact member_injective h.1 he t
    rw [family_fixed i x v t j eq,family_zero]
    exact h.2 j eq
  · obtain ⟨da,dm,lt,inj,ran⟩ := flag_interval h.1 he
    rw [finrank_pi,Fintype.card_fin] at da dm
    exact ⟨_,_,da,dm,lt,inj,ran⟩

/-- A principal open of coefficient tuples parametrizing actual
projective pencils of one input, over every field extension of ℚ. -/
theorem generic_flag [Fintype ι] (hk : 0 < Fintype.card α)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (i : ι) [DecidablePred (slots α β a i)] :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ, R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (x v : TgtIdx α β a → K),
        aeval (Sum.elim x v) R ≠ 0 → IsPencil a i (family i x v) := by
  obtain ⟨R,hr,h⟩ := generic_extended hk pos cap
  exact ⟨R,hr,fun K _ _ x v hx => pencil_of_adapted i (adapted_of_extended i (h K x v hx))⟩

end Schubert.PenFlag
