module

public import ThreeGlobal.ExchangeLRProductComplete
public import Mathlib.Data.List.Forall2

/-!
# Detect a nonzero coefficient in any grade of the product

We compute the vector once and inspect it over the finite list of partitions.
No top-area hypothesis is required. The coordinate flag supplies a geometric
interpretation of each complementary top product.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Positive

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Exchange
open Diag PairSystem Slice Product

variable {ι : Type} {n k m t : ℕ} {a b : ι → Fin k → ℕ} {F : ι → Mat n n}

def parts (s : Inside a n m) (e : Fin t ≃ ι) : List (Part k m) :=
  List.ofFn fun i => ofRows (a (e i)) (s.rows _) (s.bound _)

def test (s : Inside a n m) (e : Fin t ≃ ι) : Bool :=
  let v := Product.run (parts s e)
  (Product.parts k m).any fun z => 0 < atPart v.data z

theorem test_spec (s : Inside a n m) (e : Fin t ≃ ι) :
    test s e = true ↔ ∃ z : Part k m, 0 < coefficient (parts s e) z := by
  simp only [test,List.any_eq_true,mem_parts,true_and,decide_eq_true_eq,coefficient]

theorem parts_mono (s : Inside a n m) (r : Inside b n m) (e : Fin t ≃ ι) (le : a ≤ b) :
    List.Forall₂ (fun x y => ∀ i, get x i ≤ get y i) (parts s e) (parts r e) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [parts],fun i h h' j => ?_⟩
  have hi : i < t := by simpa [parts] using h
  simpa only [parts,List.get_eq_getElem,List.getElem_ofFn,get_ofRows] using le (e ⟨i,hi⟩) j

private theorem index (s : Inside a n m) (e : Fin t ≃ ι) :
    ∃ f : Fin (parts s e).length ≃ ι, ∀ i, labels (parts s e) i = a (f i) := by
  let h : (parts s e).length = t := List.length_ofFn
  refine ⟨(finCongr h).trans e,fun i => ?_⟩
  rw [labels,List.get_eq_getElem]
  unfold parts
  rw [List.getElem_ofFn]
  rfl

variable [Fintype ι]

theorem area (s : Inside a n m) (e : Fin t ≃ ι) :
    ((parts s e).map size).sum = total a := by
  obtain ⟨f,hf⟩ := index s e
  rw [← labels_sum]
  simp only [hf]
  exact Equiv.sum_comp f (fun i => ∑ j, a i j)

theorem augmented (s : Inside a n m) (x : Part k m) (ar : size x + total a = k*m) :
    Shape (plus (get x) a) n m := by
  refine ⟨s.size,?_,?_,?_⟩
  · rintro (_|i)
    · exact mono x
    exact s.rows i
  · rintro (_|i)
    · exact Product.bound x
    exact s.bound i
  rw [Fintype.sum_option]
  exact ar

theorem top_parts (s : Inside a n m) (e : Fin t ≃ ι) (x : Part k m)
    (ar : size x + total a = k*m) :
    top (x :: parts s e) = genericDegree ℚ n m (plus (get x) a) := by
  obtain rfl := s.size
  obtain ⟨f,hf⟩ := index s e
  rw [top_plus x (by rw [area]; exact ar)]
  symm
  refine (rearrange (augmented s x ar) (Equiv.optionCongr f.symm) ?_).2
  rintro (_|i)
  · rfl
  change labels (parts s e) (f.symm i) = a i
  rw [hf,f.apply_symm_apply]

theorem of_coefficient (s : Inside a n m) (e : Fin t ≃ ι) (hf : Tangent.Free F)
    (h : ∃ z : Part k m, 0 < coefficient (parts s e) z) :
    (planes F a m).Nonempty := by
  obtain ⟨z,hz⟩ := h
  rw [coefficient_correct] at hz
  have ar : size (dual z) + total a = k*m := by
    by_contra h
    exact hz.ne' (top_bad (dual z) (by rw [area]; exact h))
  rw [top_parts s e _ ar] at hz
  have d := (fixed_degree (Equiv.refl _) (augmented s _ ar) hf).2
  rw [← d] at hz
  obtain ⟨⟨H,hH⟩⟩ := (Nat.card_pos_iff.mp hz).1
  exact ⟨H,hH.1,fun i => hH.2 (some i)⟩

end ThreePlane.Compute.LR.Positive
