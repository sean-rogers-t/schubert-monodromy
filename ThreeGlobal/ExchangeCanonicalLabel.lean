module

public import ThreeGlobal.ExchangeNumberFlags

/-!
# Recovering a consecutive numbering from a strict order
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {Γ X Y : Type} {h : H →* Perm J} {a : I ≃ J}
  {ys : List (ℕ × ℕ)} {v : J → J → ℕ}

/-- Positivity of all internal exchange counts precludes gaps in
any presentation, even in the absence of geometric inertia. -/
theorem Numbering.present (a : Numbering π xs z) (x : Ω) (i : ℕ)
    (hi : i ≤ offDiagonal xs) : ∃ y, z x y = i := by
  cases i with
  | zero => exact ⟨x,(a.zero _ _).mpr rfl⟩
  | succ i =>
    have m : multiplicity z x (i+1) ∈ towerCounts xs := by
      rw [← a.counts x]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have h := towerCounts_pos a.tower.parameters _ m
    obtain ⟨⟨y,hy⟩⟩ := (Nat.card_pos_iff.mp h).1
    exact ⟨y,hy⟩

theorem Numbering.initial (a : Numbering π xs z) {w : Ω → Ω → ℕ}
    (lt : ∀ x y u v, z x y < z u v → w x y < w u v) (x y : Ω) :
    z x y ≤ w x y := by
  suffices ∀ i, ∀ t, z x t = i → i ≤ w x t from this _ y rfl
  intro i
  induction i with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ i ih =>
    intro t ht
    obtain ⟨u,hu⟩ := a.present x i (by have := a.bound x t; omega)
    exact (ih _ hu).trans_lt (lt x u x t (by omega))

variable {p : H →* Perm Ω} {k : Ω → Ω → ℕ} {d : Ω → Ω → ℤ}

theorem OrderedNumbers.label (a : OrderedNumbers π xs d z) (b : OrderedNumbers p ys d k) :
    z = k := by
  funext x y
  exact le_antisymm (a.1.initial (fun i j u v l => (b.2 _ _ _ _).mp ((a.2 i j u v).mpr l)) x y)
    (b.1.initial (fun i j u v l => (a.2 _ _ _ _).mp ((b.2 i j u v).mpr l)) x y)

theorem Numbering.identical (a : Numbering π xs z) (b : Numbering p ys z) :
    xs = ys := by
  obtain ⟨x⟩ := a.tower.full.nonempty
  obtain ⟨u,hu⟩ := a.present x (offDiagonal xs) le_rfl
  obtain ⟨v,hv⟩ := b.present x (offDiagonal ys) le_rfl
  have n : offDiagonal xs = offDiagonal ys := by
    have := b.bound x u
    have := a.bound x v
    omega
  apply towerCounts_injective a.tower.parameters b.tower.parameters
  rw [← a.counts x,← b.counts x,n]

end ThreePlane.Exchange.Wreath
