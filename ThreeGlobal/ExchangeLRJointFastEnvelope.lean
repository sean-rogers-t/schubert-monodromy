module

public import ThreeGlobal.ExchangeLRJointFastVertex

/-!
# One-vertex enlargements and restrictions inside a fixed interval

Maximize a source by taking a preimage inside the upper packet.
Minimize a noncentral target by adding the incoming image to the
lower packet. Each operation preserves all incident arrows.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open Module ThreePlane.Pair ThreePlane.Profile

variable {ι L : Type} [Field L] {n : ℕ}
    {ar : ι → Arrows n L} {U H : Packet ι n L}

theorem grow (b : ArmArrow ι n) (u : preserved ar U) (h : preserved ar H) (le : U ≤ H) :
    ∃ V : Packet ι n L, preserved ar V ∧ U ≤ V ∧ V ≤ H ∧
      (∀ w, w ≠ armSource b → V w = U w) ∧
      rk H (armSource b) - rk V (armSource b) ≤ rk H (armTarget b) - rk U (armTarget b) := by
  classical
  let s := armSource b
  let t := armTarget b
  let f := (matrixOf ar b).mulVecLin
  let W := H s ⊓ (U t).comap f
  let V : Packet ι n L := Function.update U s W
  have atS : V s = W := Function.update_self ..
  have away (v : ArmVertex ι n) (e : v ≠ s) : V v = U v := Function.update_of_ne e ..
  have up : U ≤ V := by
    intro v
    by_cases he : v = s
    · rw [he,atS]
      exact le_inf (le _) (fun _ hx => u b _ hx)
    exact (away v he).symm.le
  refine ⟨V,?_,up,?_,away,?_⟩
  · intro a x hx
    by_cases ha : armSource a = s
    · obtain rfl : a = b := source_inj ha
      rw [away _ (source_ne_target _).symm]
      change x ∈ V s at hx
      rw [atS] at hx
      exact hx.2
    rw [away _ ha] at hx
    exact up _ (u a _ hx)
  · intro v
    by_cases he : v = s
    · rw [he,atS]
      exact inf_le_left
    rw [away _ he]
    exact le _
  have hw : rk V s = (finrank L W : ℤ) :=
    congrArg (fun S : Submodule L _ => (finrank L S : ℤ)) atS
  have hh : U t ⊔ (H s).map f ≤ H t :=
    sup_le (le t) (Submodule.map_le_iff_le_comap.mpr (h b))
  change rk H s - rk V s ≤ _
  rw [hw]
  exact (dim_image f (H s) (U t)).trans_le
    (sub_le_sub (Int.ofNat_le.mpr (Submodule.finrank_mono hh)) le_rfl)

theorem shrink (b : ArmArrow ι n) (ne : armTarget b ≠ none)
    (u : preserved ar U) (h : preserved ar H) (le : H ≤ U) :
    ∃ V : Packet ι n L, preserved ar V ∧ H ≤ V ∧ V ≤ U ∧
      (∀ w, w ≠ armTarget b → V w = U w) ∧
      rk V (armTarget b) - rk H (armTarget b) ≤ rk U (armSource b) - rk H (armSource b) := by
  classical
  let s := armSource b
  let t := armTarget b
  let f := (matrixOf ar b).mulVecLin
  let W := H t ⊔ (U s).map f
  let V : Packet ι n L := Function.update U t W
  have atT : V t = W := Function.update_self ..
  have away (v : ArmVertex ι n) (e : v ≠ t) : V v = U v := Function.update_of_ne e ..
  have down : V ≤ U := by
    intro v
    by_cases he : v = t
    · rw [he,atT]
      exact sup_le (le _) (Submodule.map_le_iff_le_comap.mpr (u b))
    exact (away v he).le
  refine ⟨V,?_,?_,down,away,?_⟩
  · intro a x hx
    by_cases ha : armTarget a = t
    · obtain rfl : a = b := target_inj ha ne
      change _ ∈ V t
      rw [atT]
      exact Submodule.mem_sup_right ⟨x,down _ hx,rfl⟩
    rw [away _ ha]
    exact u a _ (down _ hx)
  · intro v
    by_cases he : v = t
    · rw [he,atT]
      exact le_sup_left
    rw [away _ he]
    exact le _
  have hw : rk V t = (finrank L W : ℤ) :=
    congrArg (fun S : Submodule L _ => (finrank L S : ℤ)) atT
  have hh : H s ≤ U s ⊓ (H t).comap f := le_inf (le s) (fun _ hx => h b _ hx)
  change rk V t - rk H t ≤ _
  rw [hw]
  exact (dim_image f (U s) (H t)).symm.trans_le
    (sub_le_sub le_rfl (Int.ofNat_le.mpr (Submodule.finrank_mono hh)))

end ThreePlane.Exchange.Algorithm.Joint.Fast
