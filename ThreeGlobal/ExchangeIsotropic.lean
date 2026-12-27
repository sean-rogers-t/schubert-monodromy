module

public import ThreeGlobal.ExchangeTable

/-!
# Canonicity and the isotropic remainder

Every balanced partner supplying a given window yields the same
preserved packet. Its displacement against the reverse construction
is isotropic, with the two complementary Euler vanishings.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}


def shift (H P : Packet ι n L) : VectorZ ι n := rk H - rk (H ⊓ P)

def core (H P U R : Packet ι n L) : VectorZ ι n := shift H P - (rk R - rk U)

/-- A description without a choice of neighbor or complement. -/
structure Change (ar : ι → Arrows n L) (H : Packet ι n L) (a c : VectorZ ι n)
    (T : Packet ι n L) : Prop where
  keep : preserved ar T
  cuts : Cuts ar H a c (H ⊓ T) (H ⊔ T)

variable {T V W : Packet ι n L}

variable {K : Type} [Field K] [Algebra K L] [CharZero K]


theorem change_exists (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) :
    ∃ T, Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T := by
  obtain ⟨U,R,w⟩ := window_exists hi h.keep p.keep
  obtain ⟨lo,up⟩ := swap_cuts hi h p w
  exact ⟨swapIn P U R, (swap_zero hi h p w).1.keep, by rwa [lo,up]⟩

theorem Change.eq_swap (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H) (p : Balanced ar P) :
    T = swapIn P (H ⊓ T) (H ⊔ T) := by
  have w : Window ar H P (H ⊓ T) (H ⊔ T) := f.cuts
  have b := (swap_zero hi h p w).1
  obtain ⟨lo,up⟩ := swap_cuts hi h p w
  exact determined_by_cuts h.keep b.keep f.keep (b.rigid hi) lo up

theorem Change.balanced (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H) (p : Balanced ar P) :
    Balanced ar T := by
  rw [f.eq_swap hi h p]
  exact (swap_zero hi h p f.cuts).1

theorem Change.unique (f : Change ar H a c T) (g : Change ar H a c V)
    (hi : AlgebraicIndependent K (entries ar)) (h : preserved ar H) (b : Balanced ar T) :
    V = T := by
  obtain ⟨lo,up⟩ := f.cuts.unique g.cuts
  exact determined_by_cuts h b.keep g.keep (b.rigid hi) lo up

theorem core_table (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (p : Balanced ar P) (ep : rk P = rk H) (w : Window ar H P U R) :
    let b := core H P U R
    let t := rk U + (rk R - rk H)
    euler b b = 0 ∧ euler (t-b) b = 0 ∧ euler b (dims ι n - t - b) = 0 := by
  have h1 := pair_zero hi h p
  have h2 := w.low.zero
  obtain ⟨h3,h4⟩ := upper_zero hi h.keep p.keep w
  obtain ⟨h5,h6⟩ := inside_zero hi h p w
  obtain ⟨h7,h8⟩ := (swap_zero hi h p w).2
  have h9 := bottom_zero hi h p w
  simp only [core, shift, rk_sup H P, ep, sub_left, sub_right, add_left, add_right]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  exact ⟨by omega,by omega,by omega⟩

end ThreePlane.Exchange
