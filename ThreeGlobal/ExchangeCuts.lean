module

public import ThreeGlobal.ExchangeGeneric

/-!
# Two canonical cuts for a displacement

The lower cut maximizes a single zero-weight condition. The upper cut
minimizes the sum of two nonnegative terms. The numerical data depend on
the ranks of the pair, not the chosen second solution.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}


structure Cuts (ar : ι → Arrows n L) (H : Packet ι n L) (a c : VectorZ ι n)
    (U R : Packet ι n L) : Prop where
  low : Lower ar H c U
  high : Upper ar H (a + rk U) R

abbrev Window (ar : ι → Arrows n L) (H P U R : Packet ι n L) : Prop :=
  Cuts ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) U R

variable {V W I : Packet ι n L}

theorem Cuts.unique (f : Cuts ar H a c U R) (g : Cuts ar H a c V W) :
    U = V ∧ R = W := by
  obtain rfl := f.low.unique g.low
  exact ⟨rfl, f.high.unique g.high⟩

theorem window_change (w : Window ar H P U R) (e : rk P = rk I)
    (d : rk (H ⊓ P) = rk (H ⊓ I)) : Window ar H I U R := by
  unfold Window at *
  rwa [rk_sup, e, d, ← rk_sup] at w

variable {K : Type} [Field K] [Algebra K L] [CharZero K]


theorem window_exists (hi : AlgebraicIndependent K (entries ar))
    (hh : preserved ar H) (hp : preserved ar P) :
    ∃ U R, Window ar H P U R := by
  obtain ⟨U,hu⟩ := lower_exists (H := H) (c := dims ι n - rk (H ⊔ P))
    (fun _ hj jh => mixed hi hh hj (hh.sup hp) jh le_sup_left)
  have b : ∀ J, preserved ar J → H ≤ J →
      0 ≤ euler (rk (H ⊓ P) + rk U) (dims ι n - rk J) := by
    intro J hj sj
    rw [add_left]
    exact add_nonneg (mixed hi hh (hh.inf hp) hj inf_le_left sj)
      (mixed hi hh hu.keep hj hu.le sj)
  obtain ⟨R,hr⟩ := upper_exists b
  exact ⟨U,R,hu,hr⟩

theorem lower_covers (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) : H ⊓ P ≤ U :=
  w.low.greatest _ (h.keep.inf p.keep) inf_le_left (pair_zero hi h p)

theorem upper_inside (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (w : Window ar H P U R) : R ≤ H ⊔ P :=
  w.high.least _ (h.keep.sup p.keep) le_sup_left (by
    rw [add_left, pair_zero hi h p, w.low.zero, add_zero])

theorem upper_zero (hi : AlgebraicIndependent K (entries ar)) (hh : preserved ar H)
    (hp : preserved ar P) (w : Window ar H P U R) :
    euler (rk (H ⊓ P)) (dims ι n - rk R) = 0 ∧
    euler (rk U) (dims ι n - rk R) = 0 := by
  have z := w.high.zero
  rw [add_left] at z
  have := mixed hi hh (hh.inf hp) w.high.keep inf_le_left w.high.le
  have := mixed hi hh w.low.keep w.high.keep w.low.le w.high.le
  constructor <;> omega

omit [Fintype ι] in
theorem inside_rank (i : H ≤ I) (j : I ≤ H ⊔ P) :
    rk I - rk H = rk (P ⊓ I) - rk (H ⊓ P) := by
  have si : P ⊔ I = H ⊔ P :=
    le_antisymm (sup_le le_sup_right j) (sup_le (i.trans le_sup_right) le_sup_left)
  rw [rk_inf P I, si, rk_sup]
  abel

theorem inside_nonneg (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (hI : preserved ar I) (i : H ≤ I) (j : I ≤ H ⊔ P) :
    0 ≤ euler (rk I - rk H) (dims ι n - rk (H ⊔ P)) := by
  rw [inside_rank i j, sub_left, pair_zero hi h p, sub_zero]
  exact mixed hi p.keep (p.keep.inf hI) (h.keep.sup p.keep) inf_le_left le_sup_right

end ThreePlane.Exchange
