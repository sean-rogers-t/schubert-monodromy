module

public import ThreeGlobal.ExchangeCuts
public import ThreeGlobal.ExchangeHomUnique

/-!
# Vanishing and the explicit exchanged solution

Use the other solution to supply an actual complementary subobject,
then test the resulting packet against the generic nonnegativity
inequality. This bypasses choices of general subquotient coordinates.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}

variable {K : Type} [Field K] [Algebra K L] [CharZero K]


theorem inside_zero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) :
    euler (rk R - rk H) (dims ι n - rk (H ⊔ P)) = 0 ∧
    euler (rk R - rk H) (dims ι n - rk R) = 0 := by
  have hr := upper_inside hi h p w
  have h1 := inside_nonneg hi h p w.high.keep w.high.le hr
  have h2 := euler_nonneg_of_solve h.keep w.high.keep w.high.keep (h.keep.sup p.keep)
    w.high.le hr (solve_upper hi h.keep p.keep w.high.keep w.high.le hr
      (h.rigid hi) (p.rigid hi))
  have h3 := euler_nonpos_of_homZero h.keep w.high.keep w.high.keep (top_preserved ar)
    w.high.le le_top w.high.rigid
  rw [rk_top] at h3
  simp only [sub_right] at *
  constructor <;> omega

theorem across (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) {V W : Packet ι n L}
    (v : Window ar P H V W) : P ⊓ R ≤ V := by
  apply v.low.greatest _ (p.keep.inf w.high.keep) inf_le_left
  have h1 := (inside_zero hi h p w).1
  rw [inside_rank w.high.le (upper_inside hi h p w), sub_left, pair_zero hi h p, sub_zero] at h1
  rwa [sup_comm P H]

theorem cross_rigid (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) : HomZero ar H R U H := by
  apply homZero_of_ranks w.high.keep w.low.keep w.high.le w.low.le
  intro I J hI hJ hiI iR uJ jH eq
  have hh := inside_nonneg hi h p hI hiI (iR.trans (upper_inside hi h p w))
  have rr := (inside_zero hi h p w).1
  have ee := congrArg (fun z => euler z (dims ι n - rk (H ⊔ P))) eq
  have := w.low.bound _ hJ jH
  simp only [sub_left, w.low.zero] at hh rr ee
  exact le_antisymm (w.low.greatest _ hJ jH (by omega)) uJ

theorem bottom_zero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) :
    euler (rk U - rk (H ⊓ P)) (rk H - rk U) = 0 := by
  have hu := lower_covers hi h p w
  refine le_antisymm ?_ (euler_nonneg_of_solve (h.keep.inf p.keep) w.low.keep w.low.keep
    h.keep hu w.low.le (solve_lower hi h.keep p.keep w.low.keep hu w.low.le
      (h.rigid hi) (p.rigid hi)))
  apply euler_nonpos_of_homZero (h.keep.inf p.keep) w.low.keep w.low.keep h.keep hu w.low.le
  intro X _ hX dX
  apply w.low.rigid X _ hX dX
  intro v x hx
  change x = 0 at hx
  rw [hx, Matrix.mulVec_zero]
  exact Submodule.zero_mem _

def swapIn (P U R : Packet ι n L) : Packet ι n L := U ⊔ (P ⊓ R)

theorem swap_cuts (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) :
    H ⊓ swapIn P U R = U ∧ H ⊔ swapIn P U R = R := by
  unfold swapIn
  constructor
  · rw [inf_comm,mod_sup_inf _ w.low.le,sup_eq_left]
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans (lower_covers hi h p w)
  · rw [← sup_assoc, sup_eq_left.mpr w.low.le, sup_comm, inf_comm,
      mod_inf_sup _ w.high.le, sup_comm P H, inf_eq_left.mpr (upper_inside hi h p w)]

omit [Fintype ι] in
theorem cut_rk {T : Packet ι n L} (lo : H ⊓ T = U) (up : H ⊔ T = R) :
    rk T = rk U + (rk R - rk H) := by
  rw [← lo, ← up, rk_sup_sub]
  abel

theorem swap_zero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) :
    Balanced ar (swapIn P U R) ∧ euler (rk U) (rk H - rk U) = 0 ∧
    euler (rk R - rk H) (rk H - rk U) = 0 := by
  have hk : preserved ar (swapIn P U R) := w.low.keep.sup (p.keep.inf w.high.keep)
  have ht := nonneg hi hk
  have h1 := euler_nonpos_of_homZero (bot_preserved ar) w.low.keep w.low.keep h.keep
    bot_le w.low.le w.low.rigid
  rw [rk_bot,sub_zero] at h1
  have h2 := euler_nonpos_of_homZero h.keep w.high.keep w.low.keep h.keep
    w.high.le w.low.le (cross_rigid hi h p w)
  have h3 := (upper_zero hi h.keep p.keep w).2
  have h4 := (inside_zero hi h p w).2
  obtain ⟨lo,up⟩ := swap_cuts hi h p w
  have hr := cut_rk lo up
  have hc : dims ι n - rk (swapIn P U R) = rk H - rk U + (dims ι n - rk R) := by
    rw [hr]
    abel
  have h0 : euler (rk (swapIn P U R)) (dims ι n - rk (swapIn P U R)) = 0 := by
    rw [hc,hr] at ht ⊢
    simp only [add_left, add_right] at ht ⊢
    omega
  rw [hc,hr] at ht
  simp only [add_left,add_right] at ht
  exact ⟨⟨hk,h0⟩, by omega, by omega⟩

end ThreePlane.Exchange
