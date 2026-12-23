module

public import ThreePlane.AffinePoint

/-!
# One graph chart for a finite family of planes

Over an infinite field, finitely many subspaces of the same dimension
have a common complement. Projection along it gives a retraction onto
any designated member of the family.
-/

@[expose] public section

namespace ThreePlane.Affine

open Module

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

/-- A finite family of proper subspaces misses some vector. Given a vector
outside the previous subspaces, a line in that direction meets each of
them in at most one point. -/
private theorem exists_outside [Infinite L] {ι : Type*} (W : ι → Submodule L V)
    {S : Set ι} (hS : S.Finite) (hp : ∀ i ∈ S, W i ≠ ⊤) :
    ∃ x : V, ∀ i ∈ S, x ∉ W i := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S _ hS ih =>
    obtain ⟨x, hx⟩ := ih fun j hj ↦ hp j (Set.mem_insert_of_mem _ hj)
    by_cases hxi : x ∈ W i
    · have hn : ¬ (⊤ : Submodule L V) ≤ W i :=
        fun h ↦ hp i (Set.mem_insert _ _) (top_unique h)
      obtain ⟨y, _, hy⟩ := Set.not_subset.mp hn
      let bad (j : ι) := {t : L | y + t • x ∈ W j}
      have hbad (j : ι) (hj : j ∈ S) : (bad j).Finite := by
        apply Set.Subsingleton.finite
        intro a ha b hb
        by_contra hab
        have h := (W j).sub_mem ha hb
        change y + a • x - (y + b • x) ∈ W j at h
        rw [add_sub_add_left_eq_sub, ← sub_smul] at h
        exact hx j hj (((W j).smul_mem_iff (sub_ne_zero.mpr hab)).mp h)
      obtain ⟨t, ht⟩ := (hS.biUnion hbad).exists_notMem
      refine ⟨y + t • x, ?_⟩
      intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact fun h ↦ hy (((W j).add_mem_iff_left ((W j).smul_mem t hxi)).mp h)
      · exact fun h ↦ ht (Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem hj h))
    · refine ⟨x, ?_⟩
      intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hxi
      · exact hx j hj

private theorem extend_disjoint {P W : Submodule L V} {x : V} (h : Disjoint P W)
    (hx : x ∉ P ⊔ W) : Disjoint P (W ⊔ L ∙ x) := by
  have hd := Submodule.disjoint_span_singleton_of_notMem hx
  apply Submodule.disjoint_def.mpr
  intro y hy hy'
  obtain ⟨u, hu, z, hz, he⟩ := Submodule.mem_sup.mp hy'
  have hm : z ∈ P ⊔ W := by
    have he' : z = y - u := by rw [← he, add_sub_cancel_left]
    rw [he']
    exact (P ⊔ W).sub_mem ((le_sup_left : P ≤ P ⊔ W) hy) ((le_sup_right : W ≤ P ⊔ W) hu)
  rw [Submodule.disjoint_def.mp hd z hm hz, add_zero] at he
  exact Submodule.disjoint_def.mp h y hy (he ▸ hu)

variable [FiniteDimensional L V] {S : Set (Submodule L V)} {H : Submodule L V}

private theorem finrank_sup_disjoint {P W : Submodule L V} (h : Disjoint P W) :
    finrank L ↥(P ⊔ W) = finrank L P + finrank L W := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P W
  rwa [h.eq_bot, finrank_bot, add_zero] at hd

variable [Infinite L]

/-- A common complement for a finite nonempty family of equidimensional planes. -/
theorem exists_common_complement (hS : S.Finite) (hH : H ∈ S)
    (hdim : ∀ P ∈ S, finrank L P = finrank L H) :
    ∃ W : Submodule L V, ∀ P ∈ S, IsCompl P W := by
  have aux (d : ℕ) (hd : finrank L H + d ≤ finrank L V) :
      ∃ W : Submodule L V, finrank L W = d ∧ ∀ P ∈ S, Disjoint P W := by
    induction d with
    | zero => exact ⟨⊥, finrank_bot _ _, fun _ _ ↦ disjoint_bot_right⟩
    | succ d ih =>
      obtain ⟨W, hw, hdis⟩ := ih (by omega)
      have hp (P : Submodule L V) (hP : P ∈ S) : P ⊔ W ≠ ⊤ := by
        intro he
        have h := finrank_sup_disjoint (hdis P hP)
        rw [he, finrank_top, hdim P hP, hw] at h
        omega
      obtain ⟨x, hx⟩ := exists_outside (fun P ↦ P ⊔ W) hS hp
      have hn : x ∉ W := fun h ↦ hx H hH ((le_sup_right : W ≤ H ⊔ W) h)
      have h0 : x ≠ 0 := fun he ↦ hn (he ▸ W.zero_mem)
      refine ⟨W ⊔ L ∙ x, ?_, fun P hP ↦ extend_disjoint (hdis P hP) (hx P hP)⟩
      rw [finrank_sup_disjoint (Submodule.disjoint_span_singleton_of_notMem hn),
        hw, finrank_span_singleton h0]
  have hle := H.finrank_le
  obtain ⟨W, hw, hdis⟩ := aux (finrank L V - finrank L H) (by omega)
  refine ⟨W, fun P hP ↦ ⟨hdis P hP, codisjoint_iff.mpr ?_⟩⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_sup_disjoint (hdis P hP), hdim P hP, hw, Nat.add_sub_of_le hle]

/-- Projection to the designated plane has kernel disjoint from every
plane in the finite family. Hence they all belong to one graph chart. -/
theorem exists_common_retraction (hS : S.Finite) (hH : H ∈ S)
    (hdim : ∀ P ∈ S, finrank L P = finrank L H) :
    ∃ B : Retraction H, ∀ P ∈ S, Disjoint P (LinearMap.ker B.p) := by
  obtain ⟨W, hW⟩ := exists_common_complement hS hH hdim
  let h := hW H hH
  let B : Retraction H := ⟨H.projection W h,
    fun x hx ↦ Submodule.projection_apply_left h ⟨x, hx⟩, Submodule.projection_apply_mem h⟩
  have hk : LinearMap.ker B.p = W := Submodule.ker_projection h
  exact ⟨B, fun P hP ↦ hk.symm ▸ (hW P hP).disjoint⟩

end ThreePlane.Affine
