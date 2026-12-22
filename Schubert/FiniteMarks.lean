module

public import Schubert.Incidence

@[expose] public section

/-! # Marked fibers over a field

An input tuple has finitely many marked solutions over an infinite field
exactly when it has finitely many solution planes and every intersection
is a line. A larger intersection yields a pencil of distinct markings
on a single fixed solution plane.
-/

noncomputable section
namespace Schubert.Global
open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {k : ℕ} {P : ι → Submodule K V}

abbrev Lines (U : Submodule K V) :=
  {L : Submodule K V // finrank K L = 1 ∧ L ≤ U}

abbrev Marks (H : Submodule K V) (P : ι → Submodule K V) :=
  ∀ i, Lines (H ⊓ P i)

abbrev Marked (k : ℕ) (P : ι → Submodule K V) :=
  Σ H : Solutions k P, Marks H.val P

theorem marks_nonempty (H : Solutions k P) : Nonempty (Marks H.val P) := by
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨x,hp,hh,hx⟩ := H.property.2 i
  exact ⟨⟨Submodule.span K {x},finrank_span_singleton hx,
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hh,hp⟩⟩⟩

theorem forgetMarks_surjective (k : ℕ) (P : ι → Submodule K V) :
    Function.Surjective (Sigma.fst : Marked k P → Solutions k P) :=
  fun H => ⟨⟨H, Classical.choice (marks_nonempty H)⟩,rfl⟩

variable [FiniteDimensional K V]

theorem marks_subsingleton (H : Solutions k P)
    (lines : ∀ i, finrank K (H.val ⊓ P i : Submodule K V) = 1) :
    Subsingleton (Marks H.val P) := by
  have eq (m : Marks H.val P) (i : ι) : (m i).val = H.val ⊓ P i :=
    Submodule.eq_of_le_of_finrank_le (m i).property.2
      ((lines i).trans (m i).property.1.symm).le
  exact ⟨fun m n => funext fun i => Subtype.ext ((eq m i).trans (eq n i).symm)⟩

def forgetMarksEquiv (k : ℕ) (P : ι → Submodule K V)
    (lines : ∀ H : Solutions k P, ∀ i, finrank K (H.val ⊓ P i : Submodule K V) = 1) :
    Marked k P ≃ Solutions k P where
  toFun := Sigma.fst
  invFun H := ⟨H, fun i => ⟨_, lines H i, le_rfl⟩⟩
  left_inv x := by
    obtain ⟨H,m⟩ := x
    exact congrArg (Sigma.mk H) ((marks_subsingleton H (lines H)).elim _ _)
  right_inv _ := rfl

@[simp] theorem forgetMarksEquiv_apply (k : ℕ) (P : ι → Submodule K V)
    (lines : ∀ H : Solutions k P, ∀ i, finrank K (H.val ⊓ P i : Submodule K V) = 1)
    (m : Marked k P) : forgetMarksEquiv k P lines m = m.fst := rfl

omit [FiniteDimensional K V] in
/-- Every intersection larger than a line supplies a pencil of distinct
markings with all the other marks and the solution plane fixed. -/
theorem marked_pencil (H : Solutions k P) (i : ι)
    (large : finrank K (H.val ⊓ P i : Submodule K V) ≠ 1) :
    ∃ f : K → Marked k P, Function.Injective f ∧ ∀ t, (f t).fst = H := by
  classical
  let U := H.val ⊓ P i
  obtain ⟨x,hp,hh,hx⟩ := H.property.2 i
  have hxU : x ∈ U := ⟨hh,hp⟩
  let L := Submodule.span K {x}
  have lx : x ∈ L := Submodule.mem_span_singleton_self x
  have bad : ¬ (U : Set V) ⊆ (L : Set V) := by
    intro h
    have eq : U = L := le_antisymm h ((Submodule.span_singleton_le_iff_mem _ _).mpr hxU)
    apply large
    change finrank K U = 1
    rw [eq,finrank_span_singleton hx]
  obtain ⟨y,hy,hyL⟩ := Set.not_subset.mp bad
  have outside (t : K) : y + t • x ∉ L := by
    intro h
    exact hyL (by change y ∈ L; simpa only [add_sub_cancel_right] using L.sub_mem h (L.smul_mem t lx))
  have nz (t : K) : y + t • x ≠ 0 := by
    intro he
    exact outside t (he.symm ▸ L.zero_mem)
  let lines : K → Lines U := fun t =>
    ⟨Submodule.span K {y + t • x}, finrank_span_singleton (nz t),
      (Submodule.span_singleton_le_iff_mem _ _).mpr (U.add_mem hy (U.smul_mem t hxU))⟩
  have inj : Function.Injective lines := by
    intro t s eq
    by_contra ht
    have a : y + t • x ∈ (lines t).val := Submodule.mem_span_singleton_self _
    have b : y + s • x ∈ (lines t).val := by
      rw [eq]
      exact Submodule.mem_span_singleton_self _
    have xm : x ∈ (lines t).val := by
      apply ((lines t).val.smul_mem_iff (sub_ne_zero.mpr ht)).mp
      rw [sub_smul, ← add_sub_add_left_eq_sub (t • x) (s • x) y]
      exact (lines t).val.sub_mem a b
    have same : (lines t).val = L :=
      eq_span_singleton_of_mem_of_finrank_eq_one (lines t).property.1 xm hx
    exact outside t (same ▸ a)
  let m := Classical.choice (marks_nonempty H)
  let f : K → Marked k P := fun t => ⟨H, Function.update m i (lines t)⟩
  refine ⟨f,?_, fun _ => rfl⟩
  intro t s eq
  have same : Function.update m i (lines t) = Function.update m i (lines s) :=
    sigma_mk_injective eq
  apply inj
  simpa only [Function.update_self] using congrFun same i

variable [Infinite K]

omit [FiniteDimensional K V] in
theorem lines_of_finite_marked (fin : Finite (Marked k P)) (H : Solutions k P) (i : ι) :
    finrank K (H.val ⊓ P i : Submodule K V) = 1 := by
  by_contra h
  obtain ⟨f,hf,_⟩ := marked_pencil H i h
  exact Finite.not_infinite (Finite.of_injective f hf) inferInstance

/-- The exact finite-fiber comparison over an infinite field. -/
theorem finite_marked_iff (k : ℕ) (P : ι → Submodule K V) :
    Finite (Marked k P) ↔ Finite (Solutions k P) ∧
      ∀ H : Solutions k P, ∀ i, finrank K (H.val ⊓ P i : Submodule K V) = 1 := by
  constructor
  · intro fin
    exact ⟨Finite.of_surjective _ (forgetMarks_surjective k P), lines_of_finite_marked fin⟩
  · rintro ⟨fin,lines⟩
    exact Finite.of_equiv _ (forgetMarksEquiv k P lines).symm

end Schubert.Global
