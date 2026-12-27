module

public import ThreeGlobal.ExchangeCompressDecode

/-!
# Recovering a full tower from raw orbitals and a valuation

The raw ordered-pair partition determines precisely the expanded
tower. In this comparison, the two-adic valuation of the image order
already distinguishes all the possible actions up to relabeling.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {xs ys : List (ℕ × ℕ)} {v : ℕ}

theorem Tower.compress (a : Tower π xs) :
    Wreath.compress (expandSix xs) ((imageOrder π).factorization 2) = some xs := by
  rw [a.order]
  exact compress_expandSix a.parameters

theorem Tower.pairs_twos_iff (a : Tower π xs) (b : Tower ρ ys) :
    (∃ f, PairData π ρ f) ∧
      (imageOrder π).factorization 2 = (imageOrder ρ).factorization 2 ↔ xs = ys := by
  rw [a.order,b.order,a.pairData_iff b]
  exact ⟨fun h => twos_separate a.parameters b.parameters h.1 h.2,
    fun eq => by subst ys; exact ⟨rfl,rfl⟩⟩

theorem Full.same_iff_pairs_twos (h : Full π) (k : Full ρ) :
    (∃ e, SameAction π ρ e) ↔ (∃ f, PairData π ρ f) ∧
      (imageOrder π).factorization 2 = (imageOrder ρ).factorization 2 := by
  obtain ⟨_,a⟩ := h.tower
  obtain ⟨_,b⟩ := k.tower
  exact (a.classifies b).symm.trans (a.pairs_twos_iff b).symm

/-- Rejection excludes every full tower with this expansion and this
valuation at two, even when the presenting group has a kernel. -/
theorem compress_eq_none_iff_no_tower :
    compress ys v = none ↔
      ¬ ∃ (G Ω : Type) (_ : Group G) (π : G →* Perm Ω) (xs : List (ℕ × ℕ)),
        Tower π xs ∧ expandSix xs = ys ∧ (imageOrder π).factorization 2 = v := by
  rw [compress_eq_none_iff]
  constructor
  · rintro no ⟨_,_,_,_,xs,t,eq,val⟩
    rw [t.order] at val
    exact no ⟨xs,t.parameters,eq,val⟩
  rintro no ⟨xs,hx,eq,val⟩
  obtain ⟨G,Ω,g,π,t⟩ := tower_exists xs hx
  exact no ⟨G,Ω,g,π,xs,t,eq,by rw [t.order,val]⟩

end ThreePlane.Exchange.Wreath
