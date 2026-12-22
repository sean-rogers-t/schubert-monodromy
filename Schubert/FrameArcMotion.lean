module

public import Schubert.FrameArcShear

@[expose] public section

/-! # Field derivations implementing every shear at a reordered branch frame -/

noncomputable section
namespace Schubert.FrameArc
open FrameMap FrameInputs Intrinsic Matrix Reindex Augmented

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Fintype β] {a : ι → ℕ}

local notation "d" => fun i => Fintype.card β - a i

theorem rearrange_onto (p : Equiv.Perm (α ⊕ β)) (q : Cols d) :
    Function.Surjective (fun y : Target K α β d => rearrange y p q) := by
  intro y
  refine ⟨(tEquiv (a:=a)).symm (tEquiv (a:=a) y ∘ (permute (a:=a) p q).symm),?_⟩
  apply (tEquiv (a:=a)).injective
  rw [permute_target,LinearEquiv.apply_symm_apply]
  exact funext fun j => congrArg (tEquiv (a:=a) y) ((permute (a:=a) p q).symm_apply_apply j)

theorem t_derive (D : Derivation k K K) (y : Target K α β d) :
    tEquiv (a:=a) (differentiateTarget D y) = D ∘ tEquiv (a:=a) y := by
  funext j
  rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

theorem rearrange_derive (D : Derivation k K K) (y : Target K α β d)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols d) :
    differentiateTarget D (rearrange y p q) = rearrange (differentiateTarget D y) p q := by
  apply (tEquiv (a:=a)).injective
  rw [t_derive,permute_target,permute_target,t_derive]
  rfl

theorem t_extension (E : Type*) [Field E] [Algebra K E] (y : Target K α β d) :
    tEquiv (a:=a) (mapTarget E y) = algebraMap K E ∘ tEquiv (a:=a) y := by
  funext j
  rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

theorem rearrange_extension (E : Type*) [Field E] [Algebra K E] (y : Target K α β d)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols d) :
    mapTarget E (rearrange y p q) = rearrange (mapTarget E y) p q := by
  apply (tEquiv (a:=a)).injective
  rw [t_extension,permute_target,permute_target,t_extension]
  rfl

variable [Fintype α] [Fintype ι] [DecidableEq β] [DecidableEq ι] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem motion (h : Survives k e z) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (A : Matrix β α K) (l : ∀ i, Fin (d i) → K) :
    ∃ D : Derivation k K K, differentiateTarget D (rearrange (forget z) p q) =
      shear (rearrange (forget z) p q) A l := by
  classical
  obtain ⟨dy,he⟩ := rearrange_onto p q (shear (rearrange (forget z) p q) A l)
  change rearrange dy p q = _ at he
  have good : dy ∈ allowed (graph z) (forget z) := by
    apply allowed_back (forget z) dy p q
    rw [he]
    exact shear_fits _ _ _ _
  obtain ⟨u,hu⟩ := allowed_le z good
  obtain ⟨D,hD⟩ := image_velocity e z h.prime
    (algebraic_of_finite_fiber z h.prime h.geometric) h.ramified u
  exact ⟨D,by rw [rearrange_derive,← hD,hu,he]⟩

theorem regular_motion [Algebra k E] [IsScalarTower k K E] (h : Survives k e z)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    {w : SFrame E α β a} (hw : forget w = rearrange (mapTarget E (forget z)) p q)
    (inj : Function.Injective (differential w)) (A : Matrix β α K) (l : ∀ i, Fin (d i) → K) :
    ∃ D : Derivation k E E, differentiate D w =
      ((A.map (algebraMap K E),fun i => algebraMap K E ∘ l i),0) := by
  obtain ⟨D,hD⟩ := motion h p q A l
  obtain ⟨D',ext⟩ := Derivative.extend (E:=E) D
  refine ⟨D',inj ?_⟩
  rw [differentiate_forget,shear_linear,hw,← rearrange_extension,map_derive D D' ext,hD,
    shear_extension]

end Schubert.FrameArc
