module

public import ThreePlane.Connection

/-!
Only two estimates on dimensions of spaces of velocities are required.
The spaces may come from the same framed generic point. There is no
assumption of simple branching, or of uniqueness of a ramified plane.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

lemma hyperplane_of_bound [FiniteDimensional F V] {W T : Submodule F V}
    (hw : W ≤ T) (hr : finrank F T ≤ finrank F W + 1)
    {f : Dual F V} (h0 : W ≤ LinearMap.ker f) (h1 : ¬T ≤ LinearMap.ker f) :
    T ⊓ LinearMap.ker f = W := by
  have hlt : T ⊓ LinearMap.ker f < T :=
    lt_of_le_of_ne inf_le_left (fun he => h1 (inf_eq_left.mp he))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_le (le_inf hw h0) (by omega)).symm

lemma cut_by_form [FiniteDimensional F V] {W T : Submodule F V}
    (hw : W ≤ T) (hr : finrank F T ≤ finrank F W + 1) :
    ∃ f : Dual F V, ∀ x ∈ T, f x = 0 → x ∈ W := by
  by_cases h : T ≤ W
  · exact ⟨0, fun _ hx _ => h hx⟩
  obtain ⟨x, hx, hxw⟩ := Set.not_subset.mp h
  obtain ⟨f, hfx, hker⟩ := Submodule.exists_le_ker_of_notMem hxw
  have heq := hyperplane_of_bound hw hr hker (fun hh => hfx (hh hx))
  exact ⟨f, fun y hy he => heq ▸ (show y ∈ T ⊓ LinearMap.ker f from ⟨hy, he⟩)⟩

/-- Ambient framed incidence directions with the linearized rank constraints. -/
def joint (H : Submodule F V) (U : ι → J → Submodule F V) :
    Submodule F (End F V × (ι → End F V)) where
  carrier := {p | ∀ i j, ∀ x ∈ H ⊓ U i j, (p.1 - p.2 i) x ∈ H ⊔ U i j}
  zero_mem' := by intro i j x _; simp
  add_mem' := by
    intro p q hp hq i j x hx
    change ((p.1 + q.1) - (p.2 i + q.2 i)) x ∈ _
    rw [add_sub_add_comm, LinearMap.add_apply]
    exact (H ⊔ U i j).add_mem (hp i j x hx) (hq i j x hx)
  smul_mem' := by
    intro a p hp i j x hx
    change (a • p.1 - a • p.2 i) x ∈ _
    rw [← smul_sub, LinearMap.smul_apply]
    exact (H ⊔ U i j).smul_mem a (hp i j x hx)

/-- A functional on flag velocities pulled back from a branch conormal. -/
def Normal (H : Submodule F V) (U : ι → J → Submodule F V)
    (ω : Dual F (ι → End F V)) : Prop :=
  ω ≠ 0 ∧ ∀ X Y, (X,Y) ∈ joint H U → ω Y = 0

/-- Velocities of the H-frame and input frames, with one scalar derivation
for each joint velocity. Dimensions count frame coordinates including the
stabilizers. -/
structure DivisorMotion (H : Submodule F V) (U : ι → J → Submodule F V) where
  W : Submodule F (End F V × (ι → End F V))
  moves : ∀ p ∈ W, ∃ D : Connection F V, D.Moves H p.1 ∧
    ∀ i j, D.Moves (U i j) (p.2 i)
  source : finrank F (joint H U) ≤ finrank F W + 1
  target : finrank F (ι → End F V) ≤
    finrank F (W.map (LinearMap.snd F (End F V) (ι → End F V))) + 1

namespace DivisorMotion

variable {H : Submodule F V} {U : ι → J → Submodule F V}
  {ω : Dual F (ι → End F V)} (m : DivisorMotion H U)

theorem sub : m.W ≤ joint H U := by
  intro p hp
  obtain ⟨D, hx, hy⟩ := m.moves p hp
  exact fun i j => D.incidence hx (hy i j)

variable [FiniteDimensional F V] [Fintype ι]

theorem image (n : Normal H U ω) :
    m.W.map (LinearMap.snd F (End F V) (ι → End F V)) = LinearMap.ker ω := by
  have hk : m.W.map (LinearMap.snd F (End F V) (ι → End F V)) ≤ LinearMap.ker ω := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    exact n.2 _ _ (m.sub hp)
  have hn : ¬(⊤ : Submodule F (ι → End F V)) ≤ LinearMap.ker ω := by
    intro hh
    exact n.1 (LinearMap.ker_eq_top.mp (top_unique hh))
  have ht := m.target
  have he := hyperplane_of_bound le_top (by simpa only [finrank_top] using ht) hk hn
  rwa [top_inf_eq, eq_comm] at he

variable {P : ι → Submodule F V} {e : V} {φ : ι → Dual F V}

include m in
theorem targetJets (n : Normal H U ω)
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j)
    (d : LineData H P e φ) (hω : ∀ Y, ω Y = ∑ i, φ i (Y i e)) :
    TargetTangents P e φ := by
  intro Y hy
  have hh : Y ∈ LinearMap.ker ω := LinearMap.mem_ker.mpr ((hω Y).trans hy)
  rw [← m.image n] at hh
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hh
  obtain ⟨D, _, hu⟩ := m.moves _ hp
  refine ⟨_, _, D.jet d ?_⟩
  intro i
  rcases sel i with heq | ⟨j, heq⟩
  · rw [heq]
    exact D.moves_top _
  rw [heq]
  exact hu i j

include m in
theorem sourceJets (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j) (d : LineData H P e φ) :
    SourceTangents H P e φ := by
  obtain ⟨ρ, cut⟩ := cut_by_form m.sub m.source
  refine ⟨ρ.comp (LinearMap.inr F (End F V) _), ?_⟩
  intro Y hy hρ
  have hmem : ((0 : End F V), Y) ∈ joint H U := by
    intro i j x hx
    change (0 - Y i) x ∈ H ⊔ U i j
    rw [zero_sub, LinearMap.neg_apply]
    exact (le_sup_left : H ≤ H ⊔ U i j) (H.neg_mem (hy i _ hx.1))
  obtain ⟨D, hx, hu⟩ := m.moves _ (cut _ hmem hρ)
  refine ⟨_, _, D.jet d ?_, D.fixed_plane d hx⟩
  intro i
  rcases sel i with heq | ⟨j, heq⟩
  · rw [heq]
    exact D.moves_top _
  rw [heq]
  exact hu i j

end DivisorMotion

end ThreePlane
