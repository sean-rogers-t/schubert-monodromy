module

public import ThreeGlobal.BranchCoreSign
public import ThreeGlobal.BranchArrowOrbit
public import ThreeGlobal.BranchArrowSign
public import ThreeGlobal.ExchangeWreathSigns

/-!
# From geometric comparison to a common orientation for each generator
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover Branch Wreath
open scoped IntermediateField.algebraAdjoinAdjoin

variable [CharZero K] [Fintype ι] [IsAlgClosed L]

/-- Every affine divisorial inertia element admits coherent signs on
all its transpositions. Here there is no nontrivial quotient yet. -/
theorem Problem.inertia_signed (q : Problem K ar r)
    {f : fixing K ar} (hf : f ∈ arrowInertia K ar) :
    Signed (action K ar r) (fun _ => ()) dist₀ f := by
  have iv : Function.Involutive (action K ar r f) := by
    intro X
    simpa only [sq,Perm.mul_apply,Perm.one_apply] using
      DFunLike.congr_fun (q.inertia_square hf) X
  refine ⟨fun _ => rfl,iv,?_⟩
  by_cases all : ∀ X, action K ar r f X = X
  · exact ⟨∅,fun X h => (h (all X)).elim,fun _ h => h.elim⟩
  push Not at all
  obtain ⟨P,mp⟩ := all
  obtain ⟨σ, hs, rfl⟩ := hf
  obtain ⟨T, _, _, _, _, E, _, _, j, w, x, hj, _, hc, ex, ht, lift⟩ := Branch.model hs
  obtain ⟨F, _, _, _, i, h, big⟩ := Branch.common_overfield K L E
  let ρ := h.comp w
  have : IsLocalHom ρ := by
    constructor
    intro z hz
    apply (isUnit_map_iff w z).mp
    exact isUnit_iff_ne_zero.mpr (fun e => hz.ne_zero
      ((congrArg h e).trans (map_zero h)))
  let a := unpack (ρ ∘ x)
  have ey : ρ ∘ x = entries a := (entries_unpack _).symm
  have ht' : (entryIdeal K (entries a)).height = 1 := by
    rw [← ey, show ρ ∘ x = h ∘ (w ∘ x) from rfl, entryIdeal_map, ht]
  choose l hl el using lift 1
  let f := restrictToArrows K ar σ
  have hl' (z) : j (l z) = f.val (j z) := by
    have e := hl z
    rw [pow_one] at e
    exact e
  have el' (z) : ρ (l z) = ρ z := congrArg h (el z)
  let D (X : Fiber ar r) : Duo f j ρ X :=
    Classical.choice (Duo.exists_duo q X j hj ρ hc l hl' el')
  exact Duo.coherent q hj hc i x ex ey ht' D iv mp
    (fun X Y => (D X).flat_or_rev (D Y) q hj hc i x ex ey ht' iv)

end ThreePlane.Exchange
