module

public import ThreeGlobal.ExchangeSizesSubset
public import ThreeGlobal.ExchangeValency

/-!
# Invariant partitions across one full layer

A partition refining the fibers repeats a single invariant partition of
the local action. A partition containing the fibers pulls back from the
base. Both constructions preserve invariance and control the size of
each class.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {T : Setoid Y} {R : Setoid Ω}

/-- Repeat the same partition in each fiber, keeping the fibers disjoint. -/
def within (e : Ω ≃ I × Y) (T : Setoid Y) : Setoid Ω :=
  fibers e ⊓ (T.comap fun x => (e x).2)

theorem within_iff (e : Ω ≃ I × Y) (T : Setoid Y) (x y : Ω) :
    (within e T).r x y ↔ (e x).1 = (e y).1 ∧ T.r (e x).2 (e y).2 := Iff.rfl

theorem within_slice (e : Ω ≃ I × Y) (T : Setoid Y) (i : I) :
    (within e T).comap (fun y => e.symm (i,y)) = T := by
  apply Setoid.ext
  intro x y
  change (within e T).r _ _ ↔ _
  rw [within_iff,e.apply_symm_apply,e.apply_symm_apply]
  exact and_iff_right rfl

theorem Exact.within_invariant (stage : Exact π q α e ⊥) (h : Invariant α T) :
    Invariant π (within e T) := by
  apply invariant_iff.mpr
  intro g x y r
  obtain ⟨δ,σ,_,hg⟩ := stage.forward g
  obtain ⟨eq,rel⟩ := (within_iff _ _ _ _).mp r
  rw [within_iff,hg.apply,hg.apply]
  exact ⟨congrArg (q δ) eq,by dsimp; rw [eq]; exact (h _ _ _).mpr rel⟩

theorem Exact.reconstruct_inside (stage : Exact π q α e ⊥)
    (trans : ∀ i j, ∃ δ, q δ i = j) (inv : Invariant π R) (le : R ≤ fibers e) (i : I) :
    R = within e (R.comap fun y => e.symm (i,y)) := by
  have lift := stage.within_invariant (stage.restrict_fiber inv i)
  apply le_antisymm
  · apply stage.compare_inside trans inv lift le i
    rw [within_slice]
  apply stage.compare_inside trans lift inv inf_le_left i
  rw [within_slice]

theorem reconstruct_above (le : fibers e ≤ R) (a : Y) :
    R = (R.comap (fun i => e.symm (i,a))).comap (fun x => (e x).1) := by
  have h (x) : R.r x (e.symm ((e x).1,a)) :=
    le (fibers_iff.mpr (by rw [e.apply_symm_apply]))
  apply Setoid.ext
  intro x y
  exact ⟨fun r => R.trans (R.symm (h x)) (R.trans r (h y)),
    fun r => R.trans (h x) (R.trans r (R.symm (h y)))⟩

theorem classSize_within (e : Ω ≃ I × Y) (T : Setoid Y) (x : Ω) :
    classSize (within e T) x = classSize T (e x).2 := by
  let d : {z // (within e T).r x z} ≃ {y // T.r (e x).2 y} := {
    toFun z := ⟨(e z.val).2,z.prop.2⟩
    invFun y := ⟨e.symm ((e x).1,y.val),by rw [within_iff,e.apply_symm_apply]; exact ⟨rfl,y.prop⟩⟩
    left_inv z := Subtype.ext (e.injective (by rw [e.apply_symm_apply]; exact Prod.ext z.prop.1 rfl))
    right_inv y := Subtype.ext (by simp) }
  exact Nat.card_congr d

variable [Fintype Λ] {j : ℕ} {d : Ω ≃ I × Subsets Λ j}

theorem classSize_above (d : Ω ≃ I × Subsets Λ j) (B : Setoid I) (x : Ω) :
    classSize (B.comap (fun y => (d y).1)) x =
      (Fintype.card Λ).choose j * classSize B (d x).1 :=
  base_count d (B.r (d x).1)

/-- The full local degree also occurs in the second term by taking
the discrete partition on the base. -/
theorem Exact.classSize_iff (stage : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (x : Ω) (v : ℕ) :
    (∃ R, Invariant π R ∧ classSize R x = v) ↔
    (∃ T, Invariant (subsetAction Λ j) T ∧ classSize T (d x).2 = v) ∨
    (∃ B, Invariant q B ∧ (Fintype.card Λ).choose j * classSize B (d x).1 = v) := by
  constructor
  · rintro ⟨R,inv,rfl⟩
    rcases stage.dichotomy trans subset_transitive inv with le|le
    · exact .inl ⟨_,stage.restrict_fiber inv (d x).1,
        (classSize_within d _ x).symm.trans
          (congrArg (fun S => classSize S x) (stage.reconstruct_inside trans inv le (d x).1).symm)⟩
    exact .inr ⟨_,stage.restrict_base inv (d x).2,(classSize_above d _ x).symm.trans
      (congrArg (fun S => classSize S x) (reconstruct_above le (d x).2).symm)⟩
  rintro (⟨T,h,rfl⟩|⟨B,h,rfl⟩)
  · exact ⟨_,stage.within_invariant h,classSize_within d T x⟩
  exact ⟨_,stage.transport.projects.pull h,classSize_above d B x⟩

end ThreePlane.Exchange.Wreath
