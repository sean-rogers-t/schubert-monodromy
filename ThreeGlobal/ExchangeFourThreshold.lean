module

public import ThreeGlobal.ExchangeFourMargin
public import ThreeGlobal.ExchangeFourEqual

/-! Exact positive thresholds for the four-weight problem by geometric
column removal. Every move lowers the ambient width by one. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

theorem strict_of_margin {t : ℕ} (ht : 0 < t) (card : (active a).card = 4)
    (c : Margin (active a) (weight a) (width m a) t) :
    ∀ i, weight a i < width m a := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (active a).card by omega)
  have := c p hp
  intro i
  by_cases hi : 0 < weight a i
  · have := c i (mem_active.mpr hi)
    omega
  omega

theorem threshold (K : Type) [Field K] [CharZero K] (s : Shape a (2+m) m)
    (card : (active a).card = 4) {t : ℕ} (ht : 0 < t) :
    t < genericDegree K (2+m) m a ↔ Margin (active a) (weight a) (width m a) t := by
  classical
  induction m generalizing a with
  | zero =>
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (active a).card by omega)
    have := s.bound p 0
    have := mem_active.mp hp
    unfold weight at this
    omega
  | succ m ih =>
    by_cases strict : ∀ i, weight a i < width (m+1) a
    · by_cases extra : ∃ i, 0 < a i 1
      · obtain ⟨p,hp⟩ := extra
        obtain ⟨b,sb,deg,wt,wd⟩ := strip K s strict p hp
        have act : active b = active a := by ext; simp [wt]
        rw [deg,ih sb (by rw [act,card]),act,wt,wd]
      have flat (i : ι) : a i 1 = 0 := Nat.eq_zero_of_not_pos fun h => extra ⟨i,h⟩
      have w : width (m+1) a = m+1 := by simp [width,flat]
      have total : ∑ i ∈ active a, weight a i = 2*(m+1) := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ h =>
          Nat.eq_zero_of_not_pos (mt mem_active.mpr h)), (areas s).2, w]
      by_cases light : ∀ u ∈ active a, ∀ v ∈ active a, u ≠ v → weight a u + weight a v ≤ m+1
      · have h := uniform card total light
        obtain ⟨b,_,eb,deg⟩ := equal K s flat card h
        rw [deg,w]
        constructor
        · intro le i hi
          have := h i hi
          omega
        intro c
        obtain ⟨i,hι⟩ := Finset.card_pos.mp (show 0 < (active a).card by omega)
        have := c i hι
        omega
      push Not at light
      obtain ⟨u,hu,v,hv,ne,heavy⟩ := light
      obtain ⟨b,sb,deg,fb,act,du,dv,same⟩ := pairCut K s flat strict ne heavy
      have wb : width m b = m := by simp [width,fb]
      rw [deg,ih sb (by rw [act,card]),act,wb,w]
      exact preserve card total hu hv ne heavy du dv same t
    exact iff_of_false (fun h => strict ((many_iff K s).mp (by omega)).2)
      (fun h => strict (strict_of_margin ht card h))

end ThreePlane.Compute.Four
