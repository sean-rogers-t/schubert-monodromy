module

public import ThreeGlobal.ExchangeTailBounds
public import ThreeGlobal.ExchangeTailLarge
public import ThreeGlobal.ExchangeTailLow

/-!
# Exclusion of the last-count coincidence

Under the product equality for a longer level of gap at least three,
the second count of the shorter level cannot match the final count
of the longer one. This uses only arithmetic of the parameters.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

theorem no_tail {a b p q : ℕ} (hp : 2 ≤ p) (ha : p < a) (hb : a+3 ≤ b)
    (hq : p+4 ≤ q) (eq : p*q = a*b) :
    b.choose a ≠ p.choose 2 * q.choose 2 := by
  intro same
  have force : 4 * b.choose a = a*b*((p-1)*(q-1)) := by
    rw [same,four_second_count,eq]
  have cut := tail_cutoff hp (show 2 ≤ q by omega)
  rw [eq] at cut
  have less := same.trans_lt (two_bounds hp ha hb hq eq).2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
  have h : b = a+(k+1) := by omega
  clear hk
  subst b
  by_cases low : k ≤ 4
  · exact tail_low (by omega) (by omega) low cut force
  have bound := tail_large (by omega) (by omega) less
  exact tail_middle hp ha (by omega) eq force

end ThreePlane.Exchange.Wreath.Unordered
