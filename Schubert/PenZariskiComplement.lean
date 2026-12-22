module

public import Schubert.PenZariskiFrames

@[expose] public section

/-!
# Choosing complementary columns locally

At a prescribed pair of nested planes, write two complementary vectors
as combinations of the upper columns. Also write an adapted lower basis
in the given lower frame. Reuse those combinations at neighboring pairs.
Full rank of the resulting matrix then suffices to recover both ranges.
-/

noncomputable section
namespace Schubert.PenZariski
open PenFlag FrameMap Intrinsic Module LinearMap

variable {K α β ι : Type} [Field K] [Fintype β] {a : ι → ℕ} {i : ι}

private abbrev Lower (K β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  Fin (Fintype.card β - a i) → K

private abbrev Upper (K β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  K × K × Lower K β a i

private def combine (T : Upper K β a i →ₗ[K] Upper K β a i)
    (R : Lower K β a i →ₗ[K] Lower K β a i) :
    Frames K α β a i →ₗ[K] (Upper K β a i →ₗ[K] Ambient K α β) :=
  let W := Lower K β a i
  let proj := (snd K K W).comp (snd K K (K × W))
  let ins := (inr K K _).comp (inr K K W)
  { toFun D := (D.2.1.comp T).comp (LinearMap.id - ins.comp proj) + (D.1.comp R).comp proj
    map_add' := by
      intro D E
      apply LinearMap.ext
      intro z
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro c D
      apply LinearMap.ext
      intro z
      exact (smul_add c ((D.2.1.comp T) (z - (0,0,z.2.2))) ((D.1.comp R) z.2.2)).symm }

private theorem combine_apply (T : Upper K β a i →ₗ[K] Upper K β a i)
    (R : Lower K β a i →ₗ[K] Lower K β a i) (D : Frames K α β a i)
    (z : Upper K β a i) :
    combine T R D z = (D.2.1.comp T) (z - (0,0,z.2.2)) + (D.1.comp R) z.2.2 := rfl

private theorem combine_ranges (T : Upper K β a i →ₗ[K] Upper K β a i)
    (R : Lower K β a i →ₗ[K] Lower K β a i) (D : Frames K α β a i)
    (h : Admissible D) (inj : Function.Injective (combine T R D)) :
    range (tail (combine T R D)) = range D.1 ∧ range (combine T R D) = range D.2.1 := by
  constructor
  · apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩
      rw [tail_apply,combine_apply,sub_self,map_zero,zero_add]
      exact ⟨R w,rfl⟩
    · rw [finrank_range_of_inj h.lower,finrank_range_of_inj (tail_injective inj)]
  · apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨z,rfl⟩
      rw [combine_apply]
      exact (range D.2.1).add_mem (mem_range_self D.2.1 _) (h.nested (mem_range_self D.1 _))
    · rw [finrank_range_of_inj h.upper,finrank_range_of_inj inj]

private theorem retract {V W U : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (F : W →ₗ[K] V) (A : U →ₗ[K] V) (h : Function.Injective A) (le : range F ≤ range A) :
    ∃ R : W →ₗ[K] U, A.comp R = F := by
  obtain ⟨s,hs⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr h)
  refine ⟨s.comp F,LinearMap.ext fun z => ?_⟩
  obtain ⟨w,hw⟩ := le (mem_range_self F z)
  change A (s (F z)) = F z
  rw [← hw,show s (A w) = w from DFunLike.congr_fun hs w]

theorem complement [Fintype α] (D : Frames K α β a i) (h : Admissible D) :
    ∃ L : Frames K α β a i →ₗ[K]
        ((K × K × (Fin (Fintype.card β - a i) → K)) →ₗ[K] Ambient K α β),
      Function.Injective (L D) ∧
        ∀ E : Frames K α β a i, Admissible E → Function.Injective (L E) →
          range (tail (L E)) = range E.1 ∧ range (L E) = range E.2.1 := by
  obtain ⟨x,v,g,eq⟩ := flagOf_surjective (flag D h)
  let F := extended x v i
  have eq₁ : range (tail F) = range D.1 := congrArg Flag.lo eq
  have eq₂ : range F = range D.2.1 := congrArg Flag.hi eq
  obtain ⟨T,hT⟩ := retract F D.2.1 h.upper eq₂.le
  obtain ⟨R,hR⟩ := retract (tail F) D.1 h.lower eq₁.le
  refine ⟨combine T R,?_,combine_ranges T R⟩
  have e : combine T R D = F := by
    apply LinearMap.ext
    intro z
    rw [combine_apply,hT,hR,map_sub,tail_apply,sub_add_cancel]
  rw [e]
  exact g.1

end Schubert.PenZariski
