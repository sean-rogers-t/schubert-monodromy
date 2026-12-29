module

public import ThreeGlobal.ExchangeComplexityMark

/-!
# A packet for the intersection of marked spaces

Set the ranks to zero until the chosen mark. From that mark on, pull
back the common subspace of the target. Generic injectivity makes all
nonzero ranks equal to the common dimension.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

open Module Matrix
variable [Fintype ι] {L : Type} [Field L]

noncomputable def commonPacket (ar : ι → Arrows n L) (b : ι → Fin (n+1)) : Packet ι n L
  | none => commonSub ar b
  | some (i,t) =>
    if b i ≤ t then (commonSub ar b).comap ((ar i).comp t).mulVecLin else ⊥

theorem common_kept (ar : ι → Arrows n L) (b : ι → Fin (n+1)) :
    preserved ar (commonPacket ar b) := by
  rintro ⟨i,_|t⟩ x hx
  · change x ∈ commonPacket ar b (some (i,Fin.last n)) at hx
    rw [commonPacket,ite_eq_left (Fin.le_last _),Arrows.comp_last] at hx
    exact hx
  change x ∈ commonPacket ar b (some (i,t.castSucc)) at hx
  rw [commonPacket] at hx
  split at hx
  next yes =>
    change _ ∈ commonPacket ar b (some (i,t.succ))
    rw [commonPacket,ite_eq_left (yes.trans t.castSucc_lt_succ.le)]
    rw [Arrows.comp_castSucc,mulVecLin_mul] at hx
    exact hx
  next no =>
    have zero : x = 0 := hx
    rw [zero,mulVec_zero]
    exact Submodule.zero_mem _

variable [Field K] [Algebra K L] {ar : ι → Arrows n L}

theorem common_ranks (free : AlgebraicIndependent K (entries ar))
    (b : ι → Fin (n+1)) (i : ι) (t : Fin (n+1)) :
    rk (commonPacket ar b) (some (i,t)) =
      if b i ≤ t then (finrank L (commonSub ar b) : ℤ) else 0 := by
  let Y := commonPacket ar b
  have mono : Monotone (fun t => rk Y (some (i,t))) :=
    Fin.monotone_iff_le_succ.mpr fun j => Saturate.increasing free (common_kept ar b) (i,some j)
  have hi : rk Y (some (i,Fin.last n)) ≤ rk Y none :=
    Saturate.increasing free (common_kept ar b) (i,none)
  split
  next yes =>
    refine le_antisymm ((mono (Fin.le_last t)).trans hi) (le_trans ?_ (mono yes))
    have le : commonSub ar b ≤ ((ar i).comp (b i)).mulVecLin.range :=
      Finset.inf_le (f := fun j => ((ar j).comp (b j)).mulVecLin.range) (Finset.mem_univ i)
    have eq := Submodule.finrank_map_le ((ar i).comp (b i)).mulVecLin
      ((commonSub ar b).comap ((ar i).comp (b i)).mulVecLin)
    rw [Submodule.map_comap_eq_of_le le] at eq
    let dim (U : Submodule L (Fin (b i).val → L)) := (finrank L U : ℤ)
    have d : Y (some (i,b i)) = (commonSub ar b).comap ((ar i).comp (b i)).mulVecLin :=
      ite_eq_left le_rfl
    exact (Int.ofNat_le.mpr eq).trans_eq (congrArg dim d.symm)
  next no =>
    let dim (U : Submodule L (Fin t.val → L)) := (finrank L U : ℤ)
    have d : Y (some (i,t)) = ⊥ := ite_eq_right no
    have h : dim ⊥ = 0 := by unfold dim; rw [finrank_bot,Nat.cast_zero]
    exact (congrArg dim d).trans h

end ThreePlane.Compute.LR.Separation
