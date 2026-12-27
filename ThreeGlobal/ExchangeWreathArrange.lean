module

public import ThreeGlobal.ExchangeWreathInduced

/-!
# Reordering a synchronized tower at any large primitive partition

The result supplies a presentation with exactly the prescribed final
fibers. It involves no choices of letters in those fibers beforehand.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q Ω I Λ : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {R : Setoid Ω} {B L : Setoid I} {j : ℕ}

/-- A presentation of the action with a specified last-level partition. -/
def Arranged (π : G →* Perm Ω) (R : Setoid Ω) : Prop :=
  ∃ H J A : Type, ∃ (_ : Group H) (_ : Fintype J) (_ : Fintype A)
    (h : H →* Perm J) (k : ℕ) (C : Setoid J) (d : Ω ≃ J × Subsets A k),
    Recursive h ∧ 1 ≤ k ∧ 2*k ≤ Fintype.card A ∧ Invariant h C ∧
    Exact π h (subsetAction A k) d C ∧ R = fibers d

theorem Arranged.interchange [Fintype Λ] {e : Ω ≃ I × Subsets Λ j}
    (arr : Arranged q L) (old : Exact π q (subsetAction Λ j) e B)
    (b : Invariant q B) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (le : L ≤ B) (parts : ProductParts R e L) : Arranged π R := by
  classical
  obtain ⟨H,J,A,_,_,_,h,k,C,d,prev,low,high,hc,inner,rfl⟩ := arr
  have := subset_nontrivial lo hi
  have := subset_nontrivial low high
  obtain ⟨y⟩ := (inferInstance : Nonempty (Subsets A k))
  have joint := old.joint inner le y
  obtain ⟨m,hm⟩ := joint.induced
  have : Fintype (Subsets Λ j) := Fintype.ofFinite _
  have rm : Recursive m := Recursive.layer prev lo hi (inner.restrict_base b y) (joint.base hm)
  exact ⟨G,J × Subsets Λ j,A,_,inferInstance,_,m,k,_,_,rm,low,high,
    joint.invariant hm hc,joint.last hm,parts.interchange⟩

/-- Size three suffices for the reordering argument. -/
theorem Recursive.arrange (rec : Recursive π) (inv : Invariant π R)
    (minimal : Minimal π R) (large : Large R) : Arranged π R := by
  induction rec with
  | point one =>
    obtain ⟨x,hx⟩ := one
    obtain ⟨y,_,_,_,ne,_⟩ := large x
    exact (ne (hx y).symm).elim
  | @layer _ _ H J A _ _ _ _ _ h k C d prev lo hi b _ old ih =>
    by_cases le : R ≤ fibers d
    · exact ⟨H,J,A,_,inferInstance,_,h,k,C,d,prev,lo,hi,b,old,old.no_large_refinement hi inv large le⟩
    have := subset_nontrivial lo hi
    obtain ⟨a⟩ := (inferInstance : Nonempty (Subsets A k))
    have aligned := old.aligned_of_large b lo hi inv minimal large le
    have parts := old.product_parts subset_transitive inv aligned a
    have arr := ih (old.restrict_base inv a) (parts.minimal old.transport.projects minimal)
      (parts.large large)
    exact arr.interchange old b lo hi (parts.refine aligned) parts

end ThreePlane.Exchange.Wreath

