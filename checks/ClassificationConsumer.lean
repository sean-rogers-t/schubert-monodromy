import checks.ClassificationStatement
import checks.ThreeGlobalRaw

/-!
# Checking the classification against a Mathlib-only statement

Remove even the synchronization parameter from the description of the group.
Use nonemptiness as the input, obtaining finiteness from the flag calculation.
-/

noncomputable section
namespace OrdinarySchubert

open Equiv

theorem full_iff {Ω : Type} {A : Perm Ω → Prop} :
    FullTower A ↔ ExplicitFlagAudit.Tower false A := by
  constructor
  · intro h
    induction h with
    | point one all => exact .point one all
    | step _ lo hi e image ih =>
      refine .step e ⊥ lo hi (fun δ _ i j => δ.injective.eq_iff)
        (fun _ _ _ h => h) ih (fun p => ?_)
      rw [image]
      constructor
      · rintro ⟨δ,hδ,σ,hσ⟩
        exact ⟨δ,hδ,σ,fun _ _ h => congrArg σ h,hσ⟩
      · rintro ⟨δ,hδ,σ,_,hσ⟩
        exact ⟨δ,hδ,σ,hσ⟩
  · intro h
    induction h with
    | point one all => exact .point one all
    | step e B lo hi _ single _ image ih =>
      refine .step ih lo hi e (fun p => ?_)
      rw [image]
      constructor
      · rintro ⟨δ,hδ,σ,_,hσ⟩
        exact ⟨δ,hδ,σ,hσ⟩
      · rintro ⟨δ,hδ,σ,hσ⟩
        exact ⟨δ,hδ,σ,fun i j r => congrArg σ (single rfl i j r),hσ⟩

theorem forward : Forward := by
  intro K ι _ _ _ _ n m k a hn hr hb ha
  have finite := (ExplicitFlagAudit.raw K a hn hr hb ha).2.1
  exact ⟨finite,fun pos => full_iff.mpr
    (ExplicitFlagAudit.unrestricted K a hn hr hb ha
      (Nat.card_pos_iff.mpr ⟨pos,finite⟩)).1⟩

theorem classification : Classification := by
  intro Ω A
  rw [full_iff,ExplicitFlagAudit.exact_list]
  constructor
  · rintro ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,r⟩
    refine ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,fun K _ _ _ => ?_⟩
    exact ⟨(Nat.card_pos_iff.mp (r K).1).1,(r K).2⟩
  · rintro ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,r⟩
    refine ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,fun K _ _ _ => ?_⟩
    have finite := (ExplicitFlagAudit.raw K a hn hr hb ha).2.1
    exact ⟨Nat.card_pos_iff.mpr ⟨(r K).1,finite⟩,(r K).2⟩

/-- Transport an exact image along one identification, in both directions. -/
theorem pull {Ω Ψ : Type} {A : Perm Ω → Prop} {B : Perm Ψ → Prop}
    (h : FullTower A) (f : Ψ ≃ Ω)
    (hf : ∀ p, B p ↔ A (f.permCongr p)) : FullTower B := by
  cases h with
  | point one all =>
    obtain ⟨x,hx⟩ := one
    exact .point ⟨f.symm x,fun y => f.injective ((hx _).trans (hx _).symm)⟩
      (fun p => (hf p).mpr (all _))
  | step old lo hi e image =>
    refine .step old lo hi (f.trans e) (fun p => ?_)
    rw [hf,image]
    constructor
    · rintro ⟨δ,hδ,σ,r⟩
      refine ⟨δ,hδ,σ,fun y => ?_⟩
      simpa only [permCongr_apply, symm_apply_apply, trans_apply] using r (f y)
    · rintro ⟨δ,hδ,σ,r⟩
      refine ⟨δ,hδ,σ,fun y => ?_⟩
      obtain ⟨x,rfl⟩ := f.surjective y
      simpa only [permCongr_apply, symm_apply_apply, trans_apply] using r x

open CategoryTheory AlgebraicGeometry ExplicitFlagAudit

/-- Works for any closed incidence presentation satisfying the full minors
on every affine test ring. Nonemptiness may be checked on the lifts themselves. -/
theorem incidence (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {n m k : ℕ} (a : ι → Fin k → ℕ) (hn : n = k + m)
    (hr : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) (ha : ∑ i, ∑ j, a i j = k * m)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K ι n m) (hi : IsIncidence a i) :
    Finite (Lift i) ∧ (Nonempty (Lift i) →
      FullTower (fun p : Perm (Lift i) => ∃ g, ∀ X, actsL g X (p X))) := by
  obtain ⟨fin,_,⟨e,_,move⟩,_⟩ := all_presentations K a hn hr hb ha i hi
  refine ⟨fin,fun pos => ?_⟩
  have f := (forward K ι n m k a hn hr hb ha).2 (pos.map e)
  refine pull f e (fun p => exists_congr (fun g => ?_))
  constructor
  · intro x P
    obtain ⟨y,rfl⟩ := e.surjective P
    erw [permCongr_apply, symm_apply_apply]
    exact (move g y (p y)).mp (x y)
  · intro x y
    specialize x (e y)
    erw [permCongr_apply, symm_apply_apply] at x
    exact (move g y (p y)).mpr x

/-- The converse for incidence alone. The existence clause rules out a
vacuous test. The same shape works for every field and every presentation. -/
theorem incidence_classification {Ω : Type} (A : Perm Ω → Prop) :
    FullTower A ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j) = k * m ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        (∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K ι n m), IsIncidence a i) ∧
        ∀ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K ι n m), IsIncidence a i →
          Nonempty (Lift i) ∧ ∃ e : Lift i ≃ Ω,
            ∀ p, A p ↔ ∃ g, ∀ X, actsL g X (e.symm (p (e X))) := by
  constructor
  · intro h
    obtain ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,r⟩ := (classification A).mp h
    refine ⟨ι,t,n,m,k,a,hn,hk,hm,hp,hr,hb,ha,fun K _ _ _ =>
      ⟨⟨_,_,unmarked K n m a⟩,fun Z i hi => ?_⟩⟩
    obtain ⟨pos,e,occ⟩ := r K
    obtain ⟨_,_,⟨d,_,_⟩,_⟩ := all_presentations K a hn hr hb ha i hi
    exact ⟨pos.map d.symm, IndependentPrimary.all_incidence hn hr hb ha A e occ i hi⟩
  · rintro ⟨ι,t,n,m,k,a,hn,_,_,_,hr,hb,ha,r⟩
    obtain ⟨⟨Z,i,hi⟩,all⟩ := r (AlgebraicClosure ℚ)
    obtain ⟨pos,e,occ⟩ := all Z i hi
    have full := (incidence _ _ a hn hr hb ha i hi).2 pos
    exact pull full e.symm (fun p => occ p)

#check OrdinarySchubert.every_choice
#print axioms OrdinarySchubert.every_choice
#check OrdinarySchubert.incidence_classification
#print axioms OrdinarySchubert.incidence_classification

#print OrdinarySchubert.Forward
#print OrdinarySchubert.Classification
#check OrdinarySchubert.incidence
#print axioms OrdinarySchubert.forward
#print axioms OrdinarySchubert.classification
#print axioms OrdinarySchubert.incidence

end OrdinarySchubert
