module

public import ThreeGlobal.ExchangeDegreeLimit
public import ThreeGlobal.ExchangeDegreeDecode

/-! Recover the whole list from the sharp degree-dependent view.
At a prime square a two-position observation already suffices. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {xs : List (ℕ × ℕ)} {d L : ℕ}

def decodeView (d L : ℕ) (obs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if d = 1 then []
  else if L ≤ 1 then [(d,1)]
  else if L = 2 then
    if obs = [(2,0)] then [(d.sqrt,1),(d.sqrt,1)] else [(d,1)]
  else repair d L obs

theorem decodeView_eq (v : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (deg : towerDegree xs = d) (ok : degreeLimit d ≤ L) :
    decodeView d L (view L xs) = xs := by
  have hd : 1 ≤ d := deg ▸ (degree_bounds v).1
  have no := mt (factor_iff_limit (L := L) hd).mp (not_lt.mpr ok)
  unfold Factor at no
  unfold decodeView
  split
  next one => exact (tower_degree_one v (deg.trans one)).symm
  next ne =>
    have prime (p : Nat.Prime d) : xs = [(d,1)] := by
      have e := tower_prime v (deg.symm ▸ p)
      rwa [deg] at e
    split
    next tiny =>
      rw [ite_eq_left tiny] at no
      exact (prime (((no_factor_iff hd).mp no).resolve_left ne)).symm
    next big =>
      rw [ite_eq_right big] at no
      split
      next two =>
        subst L
        rcases (no_strict_factor_iff hd).mp no with one|p|⟨p,hp,h⟩
        · exact (ne one).elim
        · rw [prime p]
          simp [view,offDiagonal]
        rcases tower_prime_square v hp (deg.trans h) with rfl|rfl <;>
          simp [view,offDiagonal,h,Nat.sqrt_eq]
      next lt =>
        rw [view,ite_eq_right big,ite_eq_right lt]
        exact repair_eq v deg (by omega) no

end ThreePlane.Exchange.Wreath.Local
