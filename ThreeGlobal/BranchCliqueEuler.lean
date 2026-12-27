module

public import ThreeGlobal.ExchangeDecrease

/-!
# The Euler table for the three choices of clique quotient

For a marked solution H and its quotient label T the rows correspond
to H ∩ T and T/(H ∩ T). The columns are the image of H in the quotient
and its cokernel. Both possible face operations preserve the table.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {H P U R T V : Packet ι n L} {a b r t d : VectorZ ι n}
    [Fintype ι]

/-- Vanishing between the two blocks of T and the two blocks of its quotient. -/
structure CliqueEuler (r t a : VectorZ ι n) : Prop where
  left_sub : euler a (r-a) = 0
  left_quot : euler a (dims ι n - t - r + a) = 0
  right_sub : euler (t-a) (r-a) = 0
  right_quot : euler (t-a) (dims ι n - t - r + a) = 0

/-- The two relative incidence dimensions and the correction for the
lift of the projected subobject have total excess zero. -/
theorem CliqueEuler.residual (e : CliqueEuler r t a)
    (hr : euler r (dims ι n - r) = 0) :
    euler a (t-a) + euler (r-a) (dims ι n - t - (r-a)) +
      euler (r-a) (t-a) = 0 := by
  have z := e.left_quot
  simp only [sub_left,sub_right,add_right] at z hr ⊢
  omega

variable [CharZero K]

theorem Window.clique_euler (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar H) (p : Balanced ar P) (ep : rk P = rk H)
    (w : Window ar H P U R) :
    let t := rk U + (rk R - rk H)
    let d := core H P U R
    CliqueEuler (rk H) t (rk U) ∧ CliqueEuler (rk H) (t-d) (rk U - d) ∧
      CliqueEuler (rk H) (t+d) (rk U) := by
  have h1 := pair_zero hi h p
  have h2 := w.low.zero
  obtain ⟨h3,h4⟩ := upper_zero hi h.keep p.keep w
  obtain ⟨h5,h6⟩ := inside_zero hi h p w
  obtain ⟨h7,h8⟩ := (swap_zero hi h p w).2
  have h9 := bottom_zero hi h p w
  simp only [core,shift,rk_sup H P,ep,sub_left,sub_right,add_right]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;>
    simp only [sub_left,sub_right,add_left,add_right] <;> omega

/-- Moving from the exchange to its lower face subtracts the edge rank
from the intersection with H. The upper face keeps that intersection. -/
theorem exchange_face_ranks (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar H) (p : Balanced ar P)
    (f : Change ar H (rk (H ⊓ P)) (dims ι n - rk (H ⊔ P)) T)
    (g : Change ar P (rk (P ⊓ H)) (dims ι n - rk (P ⊔ H)) V) :
    rk (H ⊓ (T ⊓ V)) = rk (H ⊓ T) - shift T V ∧ H ⊓ (T ⊔ V) = H ⊓ T := by
  obtain ⟨u,_⟩ := exchange_union hi h p f g
  have j : (H ⊓ T) ⊔ V = T ⊔ V :=
    le_antisymm (sup_le_sup inf_le_right le_rfl) (u.le.trans (sup_le_sup le_rfl inf_le_right))
  constructor
  · rw [← inf_assoc,rk_inf (H ⊓ T),j,shift_alt]
    abel
  rw [u,inf_comm H (_ ⊔ _),mod_sup_inf _ inf_le_left,sup_eq_left]
  exact (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans (lower_covers hi h p f.cuts)

end ThreePlane.Exchange
