module

public import ThreeGlobal.ExchangeBitsTriple

/-!
# Orientation coordinates index the permutation images left after pair tests
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

theorem Numbering.coordinates (a : Numbering π xs z) :
    ∃ B : Type, Finite B ∧ Nat.card B = mirrorCount xs ∧
      ∃ b : Isometries z → B → Bool, Coordinates π z b ∧ OnePerTriple π z b := by
  induction a with
  | @point G Ω _ π one =>
    obtain ⟨x,hx⟩ := one
    let d : Isometries (fun _ _ : Ω => (0 : ℕ)) := ⟨Equiv.refl _,fun _ _ => rfl⟩
    refine ⟨Empty,inferInstance,by simp [mirrorCount],fun _ _ => true,⟨?_,?_⟩,?_⟩
    · exact fun _ => ⟨d,funext fun i => i.elim⟩
    · exact fun _ _ => iff_of_true rfl ⟨1,fun _ => (hx _).trans (hx _).symm⟩
    exact fun _ _ _ => .inl (fun _ _ =>
      ⟨1,(hx _).trans (hx _).symm,(hx _).trans (hx _).symm,(hx _).trans (hx _).symm⟩)
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys w prev lo hi s ih =>
    have := subset_nontrivial lo hi
    obtain ⟨B,hB,nb,b,old,test⟩ := ih
    obtain ⟨C,hC,nc,c,loc⟩ := Coordinates.subset_coordinates lo hi
    let := Fintype.ofFinite C
    have small : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card,nc]; split <;> simp)
    refine ⟨B ⊕ I × C,inferInstance,?_,_,Coordinates.layer prev s old loc,
      Coordinates.triple_layer prev s loc small test⟩
    rw [Nat.card_sum,Nat.card_prod,nc,nb,prev.tower.degree,mirrorCount,add_comm]
    split <;> simp

end ThreePlane.Exchange.Wreath
