module

public import ThreeGlobal.ExchangeSizes
public import ThreeGlobal.ExchangeIntervalSubgroup

/-!
# Killing point stabilizers in a full subset tower

A normal subgroup containing one point stabilizer contains all of them.
In the induced partition, any element fixing a point acts trivially
on classes. At a full layer this collapses each fiber, except possibly
for a single parent with a two-letter alphabet.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Intervals Finset

variable {G Q Ω I Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {R : Setoid Ω}

/-- Every element fixing some point acts trivially on classes. -/
def KillsStabilizers (π : G →* Perm Ω) (R : Setoid Ω) : Prop :=
  ∀ (g : G) (x : Ω), π g x = x → ∀ y, R.r (π g y) y

theorem Intervals.kills_of_normal (tr : ∀ a b, ∃ g, π g a = b)
    {x : Ω} {H : Subgroup G} (c : point π x ≤ H) (n : H.Normal) :
    KillsStabilizers π (relation tr c) := by
  intro g a ga b
  obtain ⟨t,rfl⟩ := tr x a
  have k : t⁻¹*g*t ∈ H := c (mem_point.mpr (by
    rw [mul_assoc,map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ga]
    simp))
  have m : g ∈ H := by simpa [mul_assoc] using n.conj_mem _ k t
  obtain ⟨u,rfl⟩ := tr x b
  exact ⟨g*u,u,by simp,rfl,by simpa [mul_assoc] using n.conj_mem _ m u⁻¹⟩

theorem Exact.kills_base (stage : Exact π q α e ⊥) (k : KillsStabilizers π R) (a : Y) :
    KillsStabilizers q (R.comap fun i => e.symm (i,a)) := by
  intro δ i eq t
  obtain ⟨g,hg⟩ := stage.horizontal δ
  have h := k g (e.symm (i,a)) (by rw [hg,eq]) (e.symm (t,a))
  rw [hg] at h
  exact h

/-- When a second parent exists, any permutation supported in a single
fiber fixes a point over the other parent. -/
theorem Exact.kills_local [Nontrivial I] (stage : Exact π q α e ⊥)
    (moves : ∀ x y, ∃ p, α p x = y) (k : KillsStabilizers π R) : fibers e ≤ R := by
  intro x y r
  obtain ⟨⟨i,s⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := e.symm.surjective y
  obtain rfl := fibers_pair.mp r
  obtain ⟨l,ne⟩ := exists_ne i
  obtain ⟨p,hp⟩ := moves t s
  obtain ⟨g,hg,fix⟩ := stage.isolate i p
  have h := k g (e.symm (l,t)) (fix l ne.symm t) (e.symm (i,t))
  rwa [hg,hp] at h

variable [Fintype Λ] {j : ℕ} {d : Ω ≃ I × Subsets Λ j}

theorem subset_swap_fixes [DecidableEq Λ] (hi : 2*j ≤ Fintype.card Λ)
    (many : 3 ≤ Fintype.card Λ) (a b : Λ) :
    ∃ s, subsetAction Λ j (swap a b) s = s := by
  have enough : j ≤ ((univ.erase a).erase b).card := by
    simp only [card_erase_eq_ite,card_univ]
    split_ifs <;> omega
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq enough
  have ha : a ∉ s := fun h => (mem_erase.mp (mem_of_mem_erase (sub h))).1 rfl
  have hb : b ∉ s := fun h => (mem_erase.mp (sub h)).1 rfl
  exact ⟨⟨s,sz⟩,swap_fixed _ (iff_of_false ha hb)⟩

/-- Every letter transposition fixes a subset for an alphabet of at
least three letters. These transpositions generate the local group. -/
theorem Exact.kills_letters (stage : Exact π q (subsetAction Λ j) d ⊥)
    (hi : 2*j ≤ Fintype.card Λ) (many : 3 ≤ Fintype.card Λ)
    (k : KillsStabilizers π R) : fibers d ≤ R := by
  classical
  intro x y r
  obtain ⟨⟨i,s⟩,rfl⟩ := d.symm.surjective x
  obtain ⟨⟨l,t⟩,rfl⟩ := d.symm.surjective y
  obtain rfl := fibers_pair.mp r
  clear r
  obtain ⟨p,rfl⟩ := subset_transitive t s
  induction p using Perm.swap_induction_on with
  | one => rw [map_one,Perm.one_apply]
  | swap_mul p a b _ ih =>
    obtain ⟨u,fix⟩ := subset_swap_fixes hi many a b
    obtain ⟨g,hg,_⟩ := stage.isolate i (swap a b)
    have h := k g (d.symm (i,u)) (by rw [hg,fix]) (d.symm (i,subsetAction Λ j p t))
    rw [hg] at h
    rw [map_mul,Perm.mul_apply]
    exact R.trans h ih

end ThreePlane.Exchange.Wreath
