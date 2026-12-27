module

public import ThreeGlobal.BranchCoreNonzero

/-!
# Nonvanishing on the core for every nontrivial tangent
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}


open ThreePlane.Cover
variable [Fintype ι] [CharZero K] {ar : ι → Arrows n L}
  {H I S : Packet ι n L} {W : Submodule L (Motions ι n L)}

theorem Core.nonzero_all (c : Core ar W I S) (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar H) (e : attained ar H = W)
    (fold : ∃ X : Changes ι n L,
      (∀ b, deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b))) ∧
      (fun b => X (armTarget b) * deltaAt ar X b) ∉ attained ar H)
    (Z : Changes ι n L) (tz : Z ∈ tangents ar H) (nz : Z ∉ linearSystem H H) :
    Z ∉ linearSystem I S := by
  obtain ⟨X,tx,obs⟩ := fold
  obtain ⟨lo,hi⟩ := c.bounds h.keep e
  have le : linearSystem H H ≤ tangents ar H ⊓ linearSystem I S :=
    fun V hv => ⟨fun b _ => preserves_change h.keep h.keep V (fun v => hv v (Set.mem_univ _)) b,
      fun v _ y hy => hi v (hv v (Set.mem_univ _) y (lo v hy))⟩
  have lt : tangents ar H ⊓ linearSystem I S < tangents ar H := by
    refine lt_of_le_of_ne inf_le_left fun eq => ?_
    have a : X ∈ tangents ar H ⊓ linearSystem I S := by
      rw [eq]
      exact fun b _ => tx b
    exact c.nonzero ht h e tx obs (fun v => a.2 v (Set.mem_univ _))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have b := tangent_bound ht h
  intro zs
  apply nz
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact ⟨tz,zs⟩

end Branch

end ThreePlane.Exchange
