module

public import ThreeGlobal.ExchangeAlgorithmWrapLabels

/-! The new rectangle can have either aspect ratio. Complement subsets
when needed to put the reported layer in the canonical range. -/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open Wreath Realize Letters Realize.Spread

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
  {k m n : ℕ} {a : ι → Fin k → ℕ} {xs : List (ℕ × ℕ)}

theorem complement (j w : ℕ) :
    ∃ e, SameAction (subsetAction (Fin (j+w)) j) (subsetAction (Fin (j+w)) w) e := by
  let f : Subsets (Fin (j+w)) j ≃ Subsets (Fin (j+w)) w :=
    ⟨fun s => ⟨s.valᶜ,by rw [Finset.card_compl,s.prop,Fintype.card_fin]; omega⟩,
      fun s => ⟨s.valᶜ,by rw [Finset.card_compl,s.prop,Fintype.card_fin]; omega⟩,
      fun s => Subtype.ext (compl_compl s.val),fun s => Subtype.ext (compl_compl s.val)⟩
  refine ⟨f,SameAction.of_equivariant ?_⟩
  intro p s
  apply Subtype.ext
  ext i
  change i ∈ (subsetPerm j p s).valᶜ ↔ i ∈ (subsetPerm w p (f s)).val
  rw [Finset.mem_compl,mem_subsetPerm,mem_subsetPerm]
  exact Finset.mem_compl.symm

theorem tower_wrap_any (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    {j w : ℕ} (lo : 1 ≤ j) (pos : 1 ≤ w) :
    Tower (geometricAction K (n+((j+w)+(j+w))) (Realize.width m (j+w) j)
      (parts a m (j+w) j)) (xs ++ [(j+w,min j w)]) := by
  by_cases b : j ≤ w
  · rw [min_eq_left b]
    exact tower_wrap s h lo (by omega)
  let N := j+w
  obtain ⟨E,_,_,_,u,hu⟩ := independent_constants K (Raw N ⊕ Aux n N ⊕ Address ι n N)
  have : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  let x := u ∘ Sum.inl
  let y := u ∘ Sum.inr ∘ Sum.inl
  let z := u ∘ Sum.inr ∘ Sum.inr
  have eq : Sum.elim x (Sum.elim y z) = u := by
    funext i
    rcases i with i|(i|i) <;> rfl
  obtain ⟨_,wrap⟩ := ambient_extension (x := x) (w := y) (z := z) s h.full lo
    (show j ≤ N from Nat.le_add_right ..) (eq.symm ▸ hu)
  obtain ⟨_,same⟩ := complement j w
  have t := tower_subset (Λ := Fin (j+w)) pos (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at t
  rw [min_eq_right (le_of_not_ge b)]
  exact (h.append (t.transfer same.symm)).transfer wrap.same.symm

end ThreePlane.Exchange.Algorithm.Extension
