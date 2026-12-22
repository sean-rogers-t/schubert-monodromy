module

public import Schubert.PenPresent
public import Schubert.PenFlagOpen

@[expose] public section

/-! # Members of a pencil in the actual product of Grassmannians -/

noncomputable section
namespace Schubert.PenMember
open PenFlag Global FrameMap Intrinsic Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

/-- Geometric membership, including the fixed inputs and with no
transversality restriction. -/
def Belongs {i : ι} (P : Flag ℂ α β a i) (B : Space α β a) : Prop :=
  P.lo < (B i).toSubmodule ∧ (B i).toSubmodule < P.hi ∧
    ∀ j : {j // j ≠ i}, (B j.val).toSubmodule = P.fixed j

/-- The transverse part of a geometric pencil. -/
def domain {i : ι} (P : Flag ℂ α β a i) : Set (Locus α β a) :=
  {B | Belongs P B.val}

variable (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v)

/-- The member at the given parameter, with `none` representing infinity. -/
def member (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v) (t : Option ℂ) : Space α β a :=
  inputPoints (family i x v t) ((pencil_of_adapted i h).inj t)

theorem member_belongs (t : Option ℂ) :
    Belongs (flagOf i x v h) (member i x v h t) := by
  have ht := Set.mem_range_self (f := fun s => planes (family i x v s) i) t
  rw [flagOf_range i x v h] at ht
  exact ⟨ht.1,ht.2,flagOf_fixed i x v h t⟩

/-- There is no loss or repetition of pencil members in these coordinates. -/
theorem member_bij :
    Function.Injective (member i x v h) ∧
      ∀ B, Belongs (flagOf i x v h) B ↔ ∃ t, member i x v h t = B := by
  constructor
  · obtain ⟨_,_,_,_,_,inj,_⟩ := (pencil_of_adapted i h).flag
    intro t u eq
    exact inj (congrArg (fun B : Space α β a => (B i).toSubmodule) eq)
  · intro B
    constructor
    · rintro ⟨hl,hu,hf⟩
      have mem : (B i).toSubmodule ∈ Set.range (fun t => planes (family i x v t) i) := by
        rw [flagOf_range i x v h]
        exact ⟨hl,hu⟩
      obtain ⟨t,ht⟩ := mem
      refine ⟨t,?_⟩
      funext j
      apply Module.Grassmannian.ext
      by_cases e : j = i
      · subst j
        exact ht
      · exact (flagOf_fixed i x v h t ⟨j,e⟩).trans (hf ⟨j,e⟩).symm
    · rintro ⟨t,rfl⟩
      exact member_belongs i x v h t

end Schubert.PenMember
