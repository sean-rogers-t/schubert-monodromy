module

public import Schubert.BValLabels
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Adjacent equatorial matchings differ on at most two labels

At a branch value the common endpoint has exactly d−1 preimages.
Surjectivity of the d upper lifts onto that fiber leaves one repeated
pair and no other identifications. Any two matchings extending to the
endpoint must therefore agree off this pair.
-/

noncomputable section
namespace Schubert.BVal

open Set

variable {d : ℕ}

theorem one_pair {Z : Type*} (g : Fin d → Z) (sur : Function.Surjective g)
    (size : Nat.card Z + 1 = d) :
    ∃ u v, ∀ i, i ≠ u → i ≠ v → ∀ j, g i = g j → i = j := by
  have fin : Finite Z := Finite.of_surjective _ sur
  have dup : ¬ Function.Injective g := by
    intro inj
    have := Nat.card_le_card_of_injective g inj
    rw [Nat.card_fin] at this
    omega
  obtain ⟨u,v,h,ne⟩ : ∃ u v, g u = g v ∧ u ≠ v := by
    by_contra! h
    exact dup (fun _ _ => h _ _)
  let f : {i : Fin d // i ≠ u} → Z := fun i => g i
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨i,rfl⟩ := sur z
    by_cases e : i = u
    · exact ⟨⟨v,ne.symm⟩,h.symm.trans (congrArg g e.symm)⟩
    · exact ⟨⟨i,e⟩,rfl⟩
  have le : Nat.card {i : Fin d // i ≠ u} ≤ Nat.card Z := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun i => i = u)]
    simp
    omega
  have unique {i j} (hi : i ≠ u) (hj : j ≠ u) (e : g i = g j) : i = j :=
    congrArg Subtype.val ((onto.bijective_of_nat_card_le le).1 (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) e)
  refine ⟨u,v,fun i hi hv j hit => ?_⟩
  by_cases e : j = u
  · subst j
    exact (hv (unique hi ne.symm (hit.trans h))).elim
  exact unique hi e hit

variable {X Y : Type} [TopologicalSpace Y]
    {p : Y → X} {D : Set X} {T : Finset ℝ}
    {F : Bool → ℝ × ℝ → X} {A : Bool → Fin d → ℝ × ℝ → Y}

namespace Labels

variable (B : Hemispheres D T F) (L : Labels p D F A)
    (size : ∀ b ∈ D, Nat.card (p ⁻¹' {b}) + 1 = d)

include B L size in
theorem jump {σ τ : Equiv.Perm (Fin d)} {t : ℝ} (ht : t ∈ T)
    (hσ : Agree A σ t) (hτ : Agree A τ t) :
    ∃ u v : Fin d, ∀ i, i ≠ u → i ≠ v → σ i = τ i := by
  have inT := Ioo_subset_Icc_self (B.inside t ht)
  let g : Fin d → p ⁻¹' {F true (t,-1)} := fun i =>
    ⟨A true i (t,-1),L.over true i _ (edge_mem inT)⟩
  have sur : Function.Surjective g := by
    intro z
    obtain ⟨i,h⟩ := L.all true _ (edge_mem inT) z.val z.property
    exact ⟨i,Subtype.ext h⟩
  obtain ⟨u,v,unique⟩ := one_pair g sur (size _ ((B.bad _ inT).mpr ht))
  refine ⟨u,v,fun i hu hv => ?_⟩
  have eq : g i = g (σ.symm (τ i)) := by
    apply Subtype.ext
    change A true i (t,-1) = A true (σ.symm (τ i)) (t,-1)
    rw [hτ i,hσ _,σ.apply_symm_apply]
  exact (congrArg σ (unique i hu hv _ eq)).trans (σ.apply_symm_apply _)

include B L size in
theorem small (C : Arcs T) (m : Fin (T.card+1) → Equiv.Perm (Fin d))
    (matchArc : ∀ j t, t ∈ C.arc j → Agree A (m j) t) (j : Fin T.card) :
    ∃ u v : Fin d, ∀ i, i ≠ u → i ≠ v → m j.succ i = m j.castSucc i := by
  have bad := (C.bad _).mpr ⟨j,rfl⟩
  refine L.jump B size bad (matchArc _ _ ?_) (matchArc _ _ ?_)
  · rw [Fin.succ_castSucc]
    exact left_mem_Icc.mpr (C.order Fin.castSucc_lt_succ).le
  · exact right_mem_Icc.mpr (C.order Fin.castSucc_lt_succ).le

end Labels
end Schubert.BVal

