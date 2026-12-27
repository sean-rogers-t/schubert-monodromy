module

public import ThreeGlobal.ExchangeIsotropic

/-!
# Edge and distance formulas for the canonical transformation

The cost of two cuts is the exact loss of displacement on an edge
and an upper bound for the loss on every pair. Both statements hold
coordinate by coordinate.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}


variable {T V W : Packet ι n L}

omit [Fintype ι] in
theorem shift_alt (H P : Packet ι n L) : shift H P = rk (H ⊔ P) - rk P := by
  rw [sup_comm, rk_sup_sub, inf_comm]
  rfl

omit [Fintype ι] in
theorem shift_nonneg (H P : Packet ι n L) : 0 ≤ shift H P :=
  sub_nonneg.mpr (rk_mono inf_le_left)

omit [Fintype ι] in
theorem shift_triangle (H P V : Packet ι n L) : shift H V ≤ shift H P + shift P V := by
  have lo : (H ⊓ P) ⊓ (P ⊓ V) ≤ H ⊓ V :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have up : (H ⊓ P) ⊔ (P ⊓ V) ≤ P := sup_le inf_le_right inf_le_left
  have hm := add_le_add (rk_mono up) (rk_mono lo)
  rw [rk_mod] at hm
  intro i
  specialize hm i
  simp only [shift,Pi.sub_apply,Pi.add_apply] at *
  omega

omit [Fintype ι] in
theorem shift_bound (H P T V : Packet ι n L) (hu : rk (H ⊓ T) = rk (P ⊓ V))
    (ht : rk T = rk V) : shift H P ≤ rk (H ⊔ T) - rk (H ⊓ T) + shift T V := by
  refine (shift_triangle H T P).trans ((add_le_add le_rfl (shift_triangle T V P)).trans ?_)
  rw [shift_alt H T]
  unfold shift
  rw [inf_comm V P, ← hu, ← ht]
  exact le_of_eq (by abel)

variable {K : Type} [Field K] [Algebra K L] [CharZero K]


theorem exchange_union (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P)
    (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (g : Change ar P (rk (P ⊓ H)) (dims ι n - rk (P ⊔ H)) V) :
    T ⊔ V = (H ⊓ T) ⊔ (P ⊓ V) ∧ (H ⊓ T) ⊓ (P ⊓ V) = H ⊓ P := by
  constructor
  · refine le_antisymm (sup_le ?_ ?_) (sup_le_sup inf_le_right inf_le_right)
    · exact (f.eq_swap hi h p).le.trans (sup_le_sup_left (across hi h p f.cuts g.cuts) _)
    · rw [sup_comm (H ⊓ T)]
      exact (g.eq_swap hi p h).le.trans (sup_le_sup_left (across hi p h g.cuts f.cuts) _)
  · refine le_antisymm (inf_le_inf inf_le_left inf_le_left)
      (le_inf (lower_covers hi h p f.cuts) ?_)
    rw [inf_comm H P]
    exact lower_covers hi p h g.cuts

theorem exchange_distance (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P)
    (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (g : Change ar P (rk (P ⊓ H)) (dims ι n - rk (P ⊔ H)) V)
    (hu : rk (H ⊓ T) = rk (P ⊓ V)) (ht : rk T = rk V) :
    shift T V = core H P (H ⊓ T) (H ⊔ T) := by
  obtain ⟨u,i⟩ := exchange_union hi h p f g
  rw [shift_alt, u, rk_sup, i, ← hu, ← ht, core, shift, rk_sup H T]
  abel

theorem exchange_table (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (ep : rk P = rk H)
    (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (g : Change ar P (rk (P ⊓ H)) (dims ι n - rk (P ⊔ H)) V)
    (hu : rk (H ⊓ T) = rk (P ⊓ V)) (ht : rk T = rk V) :
    let b := shift T V
    euler b b = 0 ∧ euler (rk T - b) b = 0 ∧ euler b (dims ι n - rk T - b) = 0 := by
  rw [exchange_distance hi h p f g hu ht, cut_rk (H := H) (T := T) rfl rfl]
  exact core_table hi h p ep f.cuts

end ThreePlane.Exchange
