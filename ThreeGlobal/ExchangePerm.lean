module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Powerset

/-!
# From independent subset stabilizers to the symmetric group

Two supported permutations with just one possible common moved letter
produce a three-cycle by their commutator. Two such cycles give a pair of
disjoint swaps. Projection in a single subset stabilizer removes one swap.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters

open Equiv Finset

variable {G Λ : Type*} [Group G] {ρ : G →* Perm Λ} {r : ℕ}

/-- A permutation is supported on a set if it fixes every letter outside it. -/
def Supported (s : Finset Λ) (g : Perm Λ) : Prop :=
  ∀ z ∉ s, g z = z

/-- Every two letters of an r-subset can be related while fixing its complement. -/
def SupportedTransitive (ρ : G →* Perm Λ) (r : ℕ) : Prop :=
  ∀ s : Finset Λ, s.card = r → ∀ u ∈ s, ∀ v ∈ s, ∃ g : G, ρ g u = v ∧ Supported s (ρ g)

/-- Project the action of a setwise stabilizer to the letters in its subset.
This is one consequence of a direct product action on the two sides. -/
def Independent (ρ : G →* Perm Λ) (r : ℕ) : Prop :=
  ∀ s : Finset Λ, s.card = r → ∀ g : G, (∀ z, ρ g z ∈ s ↔ z ∈ s) →
    ∃ h : G, (∀ z ∈ s, ρ h z = ρ g z) ∧ Supported s (ρ h)

theorem Supported.mem_iff {s : Finset Λ} {g : Perm Λ} (hs : Supported s g) (z : Λ) :
    g z ∈ s ↔ z ∈ s := by
  constructor
  · intro hz
    by_contra hn
    exact hn ((hs z hn) ▸ hz)
  · intro hz
    by_contra hn
    exact hn ((g.injective (hs (g z) hn)).symm ▸ hz)

section Cycles

variable [DecidableEq Λ]

/-- The signed order of the cycle is u to v to w to u. -/
theorem commutator_cycle {a b : Finset Λ} {g h : Perm Λ} {u v w : Λ}
    (ga : Supported a g) (hb : Supported b h)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (va : v ∈ a) (wb : w ∈ b) (common : ∀ z ∈ a, z ∈ b → z = u)
    (gu : g u = v) (hu : h u = w) :
    g * h * (h * g)⁻¹ = swap u w * swap u v := by
  have vb : v ∉ b := fun hv => huv (common v va hv).symm
  have wa : w ∉ a := fun hw => huw (common w hw wb).symm
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Perm.ext
  intro z
  simp only [Perm.mul_apply]
  by_cases zu : z = u
  · rw [zu, hu, ga w wa, gu, hb v vb, swap_apply_right, swap_apply_left]
  by_cases za : z ∈ a
  · rw [hb z (fun hz => zu (common z za hz))]
    have gz := (ga.mem_iff z).mpr za
    by_cases eq : g z = u
    · rw [eq, hu, swap_apply_of_ne_of_ne huw.symm hvw.symm, swap_apply_right]
    have nev : g z ≠ v := fun he => zu (g.injective (he.trans gu.symm))
    have new : g z ≠ w := fun he => wa (he ▸ gz)
    rw [hb (g z) (fun hz => eq (common _ gz hz)), swap_apply_of_ne_of_ne eq nev,
      swap_apply_of_ne_of_ne eq new]
  rw [ga z za]
  by_cases zb : z ∈ b
  · have hz := (hb.mem_iff z).mpr zb
    by_cases eq : h z = u
    · rw [eq, gu, swap_apply_left, swap_apply_of_ne_of_ne huv.symm hvw]
    have nev : h z ≠ v := fun he => vb (he ▸ hz)
    have new : h z ≠ w := fun he => zu (h.injective (he.trans hu.symm))
    rw [ga (h z) (fun ha => eq (common _ ha hz)), swap_apply_of_ne_of_ne eq nev,
      swap_apply_of_ne_of_ne eq new]
  have nev : z ≠ v := fun he => za (he.symm ▸ va)
  have new : z ≠ w := fun he => zb (he.symm ▸ wb)
  rw [hb z zb, ga z za, swap_apply_of_ne_of_ne zu nev, swap_apply_of_ne_of_ne zu new]

variable [Fintype Λ]

/-- Choose supports of size r meeting only at u. -/
theorem meeting_supports (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) {u v w : Λ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ a b : Finset Λ, a.card = r ∧ b.card = r ∧ u ∈ a ∧ v ∈ a ∧ u ∈ b ∧ w ∈ b ∧
      ∀ z ∈ a, z ∈ b → z = u := by
  have sub : ({u, v} : Finset Λ) ⊆ univ.erase w := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_erase.mpr ⟨huw,mem_univ _⟩,mem_erase.mpr ⟨hvw,mem_univ _⟩⟩
  obtain ⟨a, ha, ah, ac⟩ := exists_subsuperset_card_eq sub
    ((card_pair huv).le.trans hr) (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  have ua : u ∈ a := ha (by simp)
  have va : v ∈ a := ha (by simp)
  have wa : w ∉ a := fun hw => (mem_erase.mp (ah hw)).1 rfl
  have sub' : ({u, w} : Finset Λ) ⊆ insert u aᶜ := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_compl.mpr wa)⟩
  have large : r ≤ (insert u aᶜ).card := by
    rw [card_insert_of_notMem (by simpa using ua), card_compl, ac]
    omega
  obtain ⟨b, hb, bh, bc⟩ := exists_subsuperset_card_eq sub' ((card_pair huw).le.trans hr) large
  refine ⟨a,b,ac,bc,ua,va,hb (by simp),hb (by simp),fun z za zb => ?_⟩
  exact (mem_insert.mp (bh zb)).resolve_right (fun he => mem_compl.mp he za)

/-- Every three-cycle belongs to the image. -/
theorem SupportedTransitive.cycle (ht : SupportedTransitive ρ r)
    (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) {u v w : Λ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ g : G, ρ g = swap u w * swap u v := by
  obtain ⟨a,b,ac,bc,ua,va,ub,wb,h⟩ := meeting_supports hr hn huv huw hvw
  obtain ⟨g,hg,ga⟩ := ht a ac u ua v va
  obtain ⟨k,hk,kb⟩ := ht b bc u ub w wb
  refine ⟨g * k * (k * g)⁻¹, ?_⟩
  rw [map_mul, map_inv, map_mul, map_mul]
  exact commutator_cycle ga kb huv huw hvw va wb h hg hk

/-- The middle two swaps in this factorization cancel. -/
theorem SupportedTransitive.double_swap (ht : SupportedTransitive ρ r)
    (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) {u v w x : Λ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hux : u ≠ x) (hwx : w ≠ x) :
    ∃ g : G, ρ g = swap u v * swap w x := by
  obtain ⟨g,hg⟩ := ht.cycle hr hn huw huv hvw.symm
  obtain ⟨h,hh⟩ := ht.cycle hr hn hwx huw.symm hux.symm
  refine ⟨g*h, ?_⟩
  rw [map_mul, hg, hh, swap_comm w u, mul_assoc, ← mul_assoc (swap u w), swap_mul_self, one_mul]

omit [Fintype Λ] in
theorem supported_swap {s : Finset Λ} {u v : Λ} (hu : u ∈ s) (hv : v ∈ s) :
    Supported s (swap u v) := by
  exact fun z hz => swap_apply_of_ne_of_ne
    (fun he => hz (he.symm ▸ hu)) (fun he => hz (he.symm ▸ hv))

/-- Isolate the swap on a selected r-subset by projecting away its complement. -/
theorem SupportedTransitive.swap (ht : SupportedTransitive ρ r) (hi : Independent ρ r)
    (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) {u v : Λ} (huv : u ≠ v) :
    ∃ g : G, ρ g = Equiv.swap u v := by
  obtain ⟨s,sub,hc⟩ := exists_superset_card_eq
    ((card_pair huv).le.trans hr) (show r ≤ Fintype.card Λ by omega)
  have hu : u ∈ s := sub (by simp)
  have hv : v ∈ s := sub (by simp)
  have hc' : 1 < sᶜ.card := by rw [card_compl, hc]; omega
  obtain ⟨w,hw,x,hx,hwx⟩ := one_lt_card.mp hc'
  have ne {z t : Λ} (hz : z ∈ s) (ht : t ∈ sᶜ) : z ≠ t :=
    fun he => mem_compl.mp ht (he ▸ hz)
  obtain ⟨g,hg⟩ := ht.double_swap hr hn huv (ne hu hw) (ne hv hw) (ne hu hx) hwx
  have hp := supported_swap hu hv
  have hq := supported_swap hw hx
  obtain ⟨k,hk,hk'⟩ := hi s hc g (by
    intro z
    rw [hg, Perm.mul_apply, hp.mem_iff]
    simpa using not_congr (hq.mem_iff z))
  refine ⟨k, Perm.ext fun z => ?_⟩
  by_cases hz : z ∈ s
  · rw [hk z hz,hg,Perm.mul_apply,hq z (by simpa using hz)]
  rw [hk' z hz,hp z hz]

end Cycles

/-- In the noncomplete case, the induced permutations on the letters
realize the entire symmetric group. No faithfulness of ρ is required. -/
theorem symmetric_of_stabilizers [Fintype Λ] (ht : SupportedTransitive ρ r)
    (hi : Independent ρ r) (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card Λ) :
    Function.Surjective ρ := by
  classical
  intro p
  induction p using Perm.swap_induction_on with
  | one => exact ⟨1, map_one ρ⟩
  | swap_mul p u v huv ih =>
    obtain ⟨g,hg⟩ := ht.swap hi hr hn huv
    obtain ⟨k,hk⟩ := ih
    exact ⟨g*k, by rw [map_mul,hg,hk]⟩

end ThreePlane.Exchange.Letters
