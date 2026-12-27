module

public import ThreeGlobal.ExchangeRecoverTwins

/-!
# The only exceptional subset level for bare pair data

If complementary subsets in a proper block are indistinguishable
outside it, compare them against a one-letter change. The two
intersection sizes are j−1 and 1, so j=2 on exactly four letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Finset Letters

variable {Λ : Type} [Fintype Λ] {j : ℕ} {T : Setoid (Subsets Λ j)}

theorem subset_twins (hi : 2*j ≤ Fintype.card Λ)
    (inv : Invariant (subsetAction Λ j) T) (same : Twins (subsetAction Λ j) T)
    (proper : ¬∀ x y, T.r x y) : (Fintype.card Λ,j) = (4,2) := by
  classical
  obtain ⟨s,t,ne,st,ext⟩ := same
  have comp := inv.compl_of_ne hi proper st ne
  have side (x) : x ∈ t.val ↔ x ∉ s.val := by rw [← comp,mem_compl]
  have count := congrArg Finset.card comp
  rw [card_compl,s.prop,t.prop] at count
  obtain ⟨u,nu⟩ := not_forall.mp (show ¬∀ u, T.r s u from
    fun h => proper (fun x y => T.trans (T.symm (h x)) (h y)))
  obtain ⟨a,ha,ua⟩ := not_subset.mp (show ¬s.val ⊆ u.val from fun h =>
    nu ((show s = u from Subtype.ext (eq_of_subset_of_card_le h
      (u.prop.trans s.prop.symm).le)) ▸ T.refl s))
  obtain ⟨b,hb,tb⟩ := not_subset.mp (show ¬u.val ⊆ t.val from fun h =>
    nu ((show t = u from Subtype.ext (eq_of_subset_of_card_le h
      (t.prop.trans u.prop.symm).le).symm) ▸ st))
  have bs : b ∈ s.val := not_not.mp (mt (side _).mpr tb)
  have ba : b ≠ a := fun e => ua (e ▸ hb)
  have hj : 0 < j := s.prop ▸ card_pos.mpr ⟨a,ha⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < t.val.card by rw [t.prop]; exact hj)
  have zs := (side z).mp hz
  let v := subsetAction Λ j (swap a z) s
  have turn := swap_move s ha zs
  have bv : b ∈ v.val := (turn _).mpr (.inr ⟨ba,bs⟩)
  have zv : z ∈ v.val := (turn _).mpr (.inl rfl)
  have outsider : ¬ T.r s v := by
    intro rel
    have sv : s ≠ v := fun h => zs (h.symm ▸ zv)
    exact tb ((inv.unique_other hi proper st rel ne sv).symm ▸ bv)
  have h := (subset_pair_iff _ _ _ _).mp (ext v outsider)
  have l : s.val ∩ v.val = s.val.erase a := by
    apply Finset.ext
    intro x
    rw [mem_inter,mem_erase,turn x]
    by_cases hx : x = z
    · simp [hx,zs]
    tauto
  have r : t.val ∩ v.val = {z} := by
    apply Finset.ext
    intro x
    rw [mem_inter,mem_singleton,turn x,side]
    by_cases hx : x = z
    · simp [hx,zs]
    tauto
  rw [l,r,card_erase_of_mem ha,s.prop,card_singleton] at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end ThreePlane.Exchange.Wreath
