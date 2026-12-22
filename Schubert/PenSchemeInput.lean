module

public import Schubert.PenZariski
public import Schubert.GlobalProjection

@[expose] public section

/-! # The two bounds and the fixed planes as a Grassmannian tuple -/

noncomputable section
namespace Schubert.PenScheme
open Module Descent Global PenFlag

/-- Lower bound, upper bound, and every other input. -/
abbrev Slot {ι : Type} (i : ι) := Option (Option {j // j ≠ i})

def size (β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) : Slot i → ℕ
  | none => Fintype.card β - a i
  | some none => Fintype.card β - a i + 2
  | some (some j) => 1 + (Fintype.card β - a j.val)

/-- Grassmannians are indexed by quotient rank. -/
def ranks (α β : Type) [Fintype α] [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι)
    (j : Slot i) : ℕ :=
  Fintype.card α + Fintype.card β - size β a i j

variable {K α β ι : Type} [Field K] [Fintype β] {a : ι → ℕ} {i : ι}

def plane (P : PenFlag.Flag K α β a i) : Slot i → Submodule K (Intrinsic.Ambient K α β)
  | none => P.lo
  | some none => P.hi
  | some (some j) => P.fixed j

theorem plane_dim (P : PenFlag.Flag K α β a i) (j : Slot i) :
    finrank K (plane P j) = size β a i j := by
  rcases j with _ | (_ | j)
  · exact P.dim_lo
  · exact P.dim_hi
  · exact P.dim_fixed j

variable [Fintype α]

def inputs (P : PenFlag.Flag K α β a i) : Inputs K α β (ranks α β a i) :=
  fun j => GrassField.ofSubmodule (plane P j) _ (by
    have le := (plane P j).finrank_le
    rw [finrank_prod,finrank_pi,finrank_pi] at le ⊢
    rw [ranks,← plane_dim P]
    exact Nat.add_sub_of_le le)

theorem inputs_injective :
    Function.Injective (inputs (K:=K) (α:=α) (β:=β) (a:=a) (i:=i)) := by
  intro P Q eq
  have h (j) : plane P j = plane Q j := congrArg Grassmannian.toSubmodule (congrFun eq j)
  exact PenFlag.Flag.ext (h none) (h (some none)) (funext fun j => h (some (some j)))

theorem map_inputs {R : Type} [CommRing R] (φ : R →+* K) (B : Inputs R α β (ranks α β a i))
    (P : PenFlag.Flag K α β a i) (eq : mapInputs φ B = inputs P) (j : Slot i) :
    (mapPlane φ (B j)).toSubmodule = plane P j :=
  congrArg Grassmannian.toSubmodule (congrFun eq j)

end Schubert.PenScheme
