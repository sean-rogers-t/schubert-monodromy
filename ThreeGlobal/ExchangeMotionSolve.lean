module

public import ThreeGlobal.ExchangeHomBase
public import ThreeGlobal.ExchangeMotion
import Mathlib.Tactic.Abel

/-!
# Differentials on either side of a rigid pair

Between the intersection and the first subrepresentation, or between
the first and the sum, lift the prescribed motion modulo the middle
packet to a motion preserving both members of the pair. Rigidity then
forces the simultaneous vertex change to preserve both members too.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

/-- Kill P at the source, then project the result onto H. -/
private theorem lift_lower {Hs Ps Us : Submodule L (Fin n → L)}
    {Ht Pt Ut : Submodule L (Fin m → L)} {N : Matrix (Fin m) (Fin n) L}
    (hus : Us ≤ Hs) (hut : Ut ≤ Ht)
    (hi : N ∈ stable (Hs ⊓ Ps) Ut) (hu : N ∈ stable Us Ht) :
    ∃ M, M ∈ stable Hs Ht ∧ M ∈ stable Ps Pt ∧ N - M ∈ stable Us Ut := by
  have h : N ∈ stable Us Ut ⊔ stable Ps ⊥ := by
    rw [stable_sup, sup_bot_eq]
    exact fun x hx => hi x ⟨hus hx.1, hx.2⟩
  obtain ⟨E, he, F, hf, e⟩ := Submodule.mem_sup.mp h
  have hN : N - E = F := by rw [← e, add_sub_cancel_left]
  have hF : F ∈ stable Us Ht := by
    rw [← hN]
    exact (stable Us Ht).sub_mem hu (fun x hx => hut (he x hx))
  obtain ⟨R, hr, hfix⟩ := matrix_projection Ht
  refine ⟨R * F, ?_, ?_, ?_⟩
  · intro x _
    rw [← Matrix.mulVec_mulVec]
    exact hr _
  · intro x hx
    rw [← Matrix.mulVec_mulVec, show F *ᵥ x = 0 from hf x hx, Matrix.mulVec_zero]
    exact Pt.zero_mem
  · intro x hx
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hfix _ (hF _ hx),
      ← Matrix.sub_mulVec, ← e, add_sub_cancel_right]
    exact he x hx

/-- Force the image into P, then kill H at the source. -/
private theorem lift_upper {Hs Ps Us : Submodule L (Fin n → L)}
    {Ht Pt Ut : Submodule L (Fin m → L)} {N : Matrix (Fin m) (Fin n) L}
    (hsu : Hs ≤ Us) (htu : Ht ≤ Ut)
    (hh : N ∈ stable Hs Ut) (hu : N ∈ stable Us (Ht ⊔ Pt)) :
    ∃ M, M ∈ stable Hs Ht ∧ M ∈ stable Ps Pt ∧ N - M ∈ stable Us Ut := by
  have h : N ∈ stable Us Ut ⊔ stable ⊤ Pt := by
    rw [stable_sup, inf_top_eq]
    exact fun x hx => (sup_le_sup_right htu Pt) (hu x hx)
  obtain ⟨E, he, F, hf, e⟩ := Submodule.mem_sup.mp h
  have hN : N - E = F := by rw [← e, add_sub_cancel_left]
  have hF : F ∈ stable Hs Ut := by
    rw [← hN]
    exact (stable Hs Ut).sub_mem hh (fun x hx => he x (hsu hx))
  obtain ⟨R, hr, hfix⟩ := matrix_projection Hs
  refine ⟨F - F * R, ?_, ?_, ?_⟩
  · intro x hx
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hfix _ hx, sub_self]
    exact Ht.zero_mem
  · intro x _
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    exact Pt.sub_mem (hf _ Submodule.mem_top) (hf _ Submodule.mem_top)
  · rw [show N - (F - F * R) = E + F * R by rw [← e]; abel]
    intro x hx
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Ut.add_mem (he _ hx) (hF _ (hr x))

variable {ar : ι → Arrows n L} {H P U : Packet ι n L}

private theorem rigid_change (fH : HomZero ar ⊥ H H ⊤) (X : Changes ι n L)
    (hd : ∀ b, deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b))) :
    ∀ v, X v ∈ stable (H v) (H v) := by
  apply fH X _ _ hd
  · intro v x hx
    rw [show x = 0 from hx, Matrix.mulVec_zero]
    exact (H v).zero_mem
  · exact fun _ _ _ => Submodule.mem_top

variable [CharZero K] [Fintype ι]

private theorem rigid_motion (hi : AlgebraicIndependent K (entries ar))
    (hH : preserved ar H) (hP : preserved ar P) (hU : preserved ar U)
    (hcomp : U ≤ H ∨ H ≤ U) (fH : HomZero ar ⊥ H H ⊤) (fP : HomZero ar ⊥ P P ⊤)
    (N : Motions ι n L)
    (hlift : ∀ b, ∃ M, M ∈ stable (H (armSource b)) (H (armTarget b)) ∧
      M ∈ stable (P (armSource b)) (P (armTarget b)) ∧
      N b - M ∈ stable (U (armSource b)) (U (armTarget b))) :
    ∃ X : Changes ι n L, (∀ v, X v ∈ stable (H v) (H v)) ∧
      (∀ v, X v ∈ stable (P v) (P v)) ∧
      ∀ b, N b - deltaAt ar X b ∈ stable (U (armSource b)) (U (armTarget b)) := by
  choose M mh mp mu using hlift
  have hm : ∃ X : Changes ι n L, ∀ b,
      M b - deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b)) ∧
      M b - deltaAt ar X b ∈ stable (P (armSource b)) (P (armTarget b)) ∧
      M b - deltaAt ar X b ∈ stable (U (armSource b)) (U (armTarget b)) := by
    rcases hcomp with h | h
    · exact triple_motion hi hH hP hU h M
    · obtain ⟨X, hx⟩ := triple_motion hi hU hP hH h M
      exact ⟨X, fun b => ⟨(hx b).2.2, (hx b).2.1, (hx b).1⟩⟩
  obtain ⟨X, hx⟩ := hm
  refine ⟨X, rigid_change fH X ?_, rigid_change fP X ?_, fun b => ?_⟩
  · intro b
    simpa only [sub_sub_cancel] using
      (stable (H (armSource b)) (H (armTarget b))).sub_mem (mh b) (hx b).1
  · intro b
    simpa only [sub_sub_cancel] using
      (stable (P (armSource b)) (P (armTarget b))).sub_mem (mp b) (hx b).2.1
  · simpa only [sub_add_sub_cancel] using (stable _ _).add_mem (mu b) (hx b).2.2

/-- For a packet U between the intersection and H, the differential
from U/(H ∩ P) to H/U is surjective. -/
theorem solve_lower (hi : AlgebraicIndependent K (entries ar)) (hH : preserved ar H)
    (hP : preserved ar P) (hU : preserved ar U) (hiU : H ⊓ P ≤ U) (huH : U ≤ H)
    (fH : HomZero ar ⊥ H H ⊤) (fP : HomZero ar ⊥ P P ⊤) :
    Solves ar (H ⊓ P) U U H := by
  intro N hn ht
  obtain ⟨X, hx, hp, h⟩ := rigid_motion hi hH hP hU (.inl huH) fH fP N
    (fun b => lift_lower (huH _) (huH _) (hn b) (ht b))
  refine ⟨X, ?_, ?_, h⟩
  · exact fun v x h => hiU v ⟨hx v x h.1, hp v x h.2⟩
  · exact fun v x h => hx v x (huH v h)

/-- For a packet U between H and the sum, the differential
from U/H to (H + P)/U is surjective. -/
theorem solve_upper (hi : AlgebraicIndependent K (entries ar)) (hH : preserved ar H)
    (hP : preserved ar P) (hU : preserved ar U) (hhU : H ≤ U) (huS : U ≤ H ⊔ P)
    (fH : HomZero ar ⊥ H H ⊤) (fP : HomZero ar ⊥ P P ⊤) :
    Solves ar H U U (H ⊔ P) := by
  intro N hn ht
  obtain ⟨X, hx, hp, h⟩ := rigid_motion hi hH hP hU (.inr hhU) fH fP N
    (fun b => lift_upper (hhU _) (hhU _) (hn b) (ht b))
  refine ⟨X, ?_, ?_, h⟩
  · exact fun v x h => hhU v (hx v x h)
  · intro v x h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (huS v h)
    rw [Matrix.mulVec_add]
    exact Submodule.mem_sup.mpr ⟨_, hx v _ hy, _, hp v _ hz, rfl⟩

end ThreePlane.Exchange
