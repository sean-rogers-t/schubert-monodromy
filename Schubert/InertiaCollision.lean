module

public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # One lost sheet gives a unique collision -/

namespace Schubert.Inertia

/-- A permutation inside fibers carrying one of the two collided sheets
to the other must be the corresponding transposition. -/
theorem collision {A B : Type*} [Finite A] (f : A → B) (s : Function.Surjective f)
    (count : Nat.card B + 1 = Nat.card A) :
    ∃ x y, x ≠ y ∧ f x = f y ∧ ∀ τ : A → A, Function.Injective τ →
      τ x = y → (∀ z, f (τ z) = f z) →
        τ y = x ∧ ∀ z, z ≠ x → z ≠ y → τ z = z := by
  classical
  have : Finite B := Finite.of_surjective f s
  have ninj : ¬ Function.Injective f := by
    intro inj
    have := Nat.card_le_card_of_injective f inj
    omega
  rw [Function.Injective] at ninj
  push Not at ninj
  obtain ⟨x,y,hxy,ne⟩ := ninj
  let t (z : {a : A // a ≠ x}) := f z.val
  have st : Function.Surjective t := by
    intro b
    obtain ⟨a,rfl⟩ := s b
    by_cases ha : a = x
    · exact ⟨⟨y,Ne.symm ne⟩,hxy.symm.trans (congrArg f ha.symm)⟩
    · exact ⟨⟨a,ha⟩,rfl⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have card : Fintype.card {a : A // a ≠ x} = Fintype.card B := by
    rw [Fintype.card_subtype_compl (fun a => a = x)]
    have h1 : Fintype.card {a : A // a = x} = 1 := by simp
    simp only [Nat.card_eq_fintype_card] at count
    rw [h1,← count,Nat.add_sub_cancel]
  have ht := (Finite.injective_iff_surjective_of_equiv (f:=t)
    (Fintype.equivOfCardEq card)).mpr st
  refine ⟨x,y,ne,hxy,?_⟩
  intro τ hτ tx same
  have fix (z : A) (nz : z ≠ x) (nt : τ z ≠ x) : τ z = z :=
    congrArg Subtype.val (ht (a₁:=⟨τ z,nt⟩) (a₂:=⟨z,nz⟩) (same z))
  have ty : τ y = x := by
    by_contra hy
    exact ne (hτ (tx.trans (fix y (Ne.symm ne) hy).symm))
  exact ⟨ty,fun z zx zy => fix z zx (fun e => zy (hτ (e.trans ty.symm)))⟩

end Schubert.Inertia
