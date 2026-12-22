module

public import Schubert.Vertical
public import Schubert.SliceCoordinates
public import Schubert.GrassCritical
public import Schubert.AdaptedSplit

@[expose] public section

/-!
# Cutting out the Grassmannian slice through the ramified point

Every basis velocity lifts. The kernel of the frame differential is
tangent to every such slice. A nonzero kernel direction differentiates
the source prime nontrivially. A target direction outside the differential
image differentiates the branch equation nontrivially, and can be chosen
inside the normalized target.
-/

noncomputable section
namespace Schubert.Descent
open Module FrameMap GrassGraph GrassIncidence Augmented Intrinsic Jet MvPolynomial

variable {K k α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] {d : ι → ℕ} {a : ι → ℕ} {γ : ι → Type*}

abbrev Co (K α β : Type*) [Field K] {ι : Type*} (d : ι → ℕ) (i : ι) :=
  Fin (finrank K (Ambient K α β) - finrank K (K × (Fin (d i) → K)))

def centered (F : Target K α β d) (inj : ∀ i, Function.Injective (frameLin F i)) :
    Splittings K α β d (Co K α β d) := fun i => adapted _ (inj i)

theorem centered_normal (F : Target K α β d) (inj : ∀ i, Function.Injective (frameLin F i)) :
    Normalized (centered F inj) F := fun i => adapted_proj _ (inj i)

variable (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (z : SFrame K α β a)

/-- Lifting the image of the vertical retraction suffices to
remove every second-order error in the slicing equations. -/
theorem slice_onto (norm : Normalized s (forget z)) (b : TgtIdx α β a → K) :
    ∃ w : SrcIdx α β a → K, P (a := a) s (forget z)
      (vector (entries z) w (polynomials K α β a)) = P (a := a) s (forget z) b := by
  obtain ⟨Y,rfl⟩ := (tEquiv (R := K) (α := α) (β := β) (a := a)).surjective b
  obtain ⟨v,hv⟩ := lifts s z Y
  refine ⟨entries v,?_⟩
  rw [poly_diff,P_apply,P_apply,hv,idempotent _ _ norm]

variable [Fintype ι] [DecidableEq ι] [DecidableEq β] [DecidableEq α] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

omit [DecidableEq α] [CharZero K] in
theorem has_chart (h : Survives k e z) :
    ∃ s : Splittings K α β (fun i => Fintype.card β - a i)
      (Co K α β (fun i => Fintype.card β - a i)),
      Normalized s (forget z) ∧ OpenTail z.1.1 (forget z) := by
  have inj := frame_inj z h.marks (tail_inj h)
  refine ⟨centered _ inj,centered_normal _ inj,fun i => ?_⟩
  have hi : Function.Injective (tail z.1.1 (forget z) i) := by
    rw [tail,forget,add_sub_cancel_left]
    exact tail_inj h i
  obtain ⟨L,hL⟩ := (tail z.1.1 (forget z) i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L,fun x => DFunLike.congr_fun hL x⟩

theorem source_direction (h : Survives k e z) (f : MvPolynomial (SrcIdx α β a) k)
    (hf : ∀ p : MvPolynomial (SrcIdx α β a) k, aeval (entries z) p = 0 ↔ f ∣ p) :
    ∃ v : SFrame K α β a, differential z v = 0 ∧
      evalK (entries z) (diff (entries v) (MvPolynomial.map (algebraMap k K) f)) ≠ 0 := by
  have dim := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  have ni : ¬ Function.Injective (differential z) :=
    fun hi => h.ramified ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi)
  rw [injective_iff_map_eq_zero] at ni
  push Not at ni
  obtain ⟨v,hv,ne⟩ := ni
  refine ⟨v,hv,fun bad => ?_⟩
  obtain ⟨D,hD⟩ := extend_velocity _ _ h.prime f hf bad
  have vd : differentiate D z = v :=
    entries_injective (funext fun j => (entries_diff D z j).trans (hD j))
  rw [← vd,differentiate_forget] at hv
  have alg := algebraic_of_finite_fiber z h.prime h.geometric
  have zero := Derivative.rigid _ alg D (zero_entries _ _ hv)
  apply ne
  apply entries_injective
  funext j
  rw [← hD,zero,map_zero]
  rfl

theorem target_direction (h : Survives k e z) (norm : Normalized s (forget z))
    (b : MvPolynomial (TgtIdx α β a) k)
    (hb : ∀ p : MvPolynomial (TgtIdx α β a) k, aeval (values z) p = 0 ↔ b ∣ p) :
    ∃ v : TgtIdx α β a → K, P (a := a) s (forget z) v = 0 ∧
      evalK (values z) (diff v (MvPolynomial.map (algebraMap k K) b)) ≠ 0 := by
  have ram := h.ramified
  unfold Function.Surjective at ram
  push Not at ram
  obtain ⟨Y,hY⟩ := ram
  let Y' := Y - vertical s (forget z) Y
  refine ⟨tEquiv (a := a) Y',?_,fun bad => ?_⟩
  · rw [P_apply, show vertical s (forget z) Y' = 0 from by
      rw [show Y' = _ from rfl, map_sub, idempotent s _ norm,sub_self],map_zero]
  obtain ⟨D,hD⟩ := extend_velocity _ _ h.branch b hb bad
  have he : differential z (differentiate D z) = Y' := by
    rw [differentiate_forget]
    apply (tEquiv (a := a)).injective
    rw [target_diff]
    exact funext hD
  obtain ⟨w,hw⟩ := lifts s z Y
  apply hY (differentiate D z + w)
  rw [map_add, he, hw]
  exact sub_add_cancel _ _

end Schubert.Descent
