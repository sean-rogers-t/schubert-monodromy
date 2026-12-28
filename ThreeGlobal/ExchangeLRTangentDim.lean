module

public import ThreeGlobal.ExchangeLRTangentBase
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting the free coordinates of a Grassmannian chart
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Finset Module

variable {n k : ℕ} {P : Fin k → Fin n}

private theorem left_part (hp : StrictMono P) (j : Fin k) :
    univ.image P ∩ Iio (P j) = (Iio j).image P := by
  ext i
  simp only [mem_inter, mem_image, mem_univ, true_and, mem_Iio]
  constructor
  · rintro ⟨⟨r,rfl⟩,h⟩
    exact ⟨r,hp.lt_iff_lt.mp h,rfl⟩
  rintro ⟨r,h,rfl⟩
  exact ⟨⟨r,rfl⟩,hp h⟩

private theorem right_part (hp : StrictMono P) (j : Fin k) :
    univ.image P ∩ Ioi (P j) = (Ioi j).image P := by
  ext i
  simp only [mem_inter, mem_image, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨⟨r,rfl⟩,h⟩
    exact ⟨r,hp.lt_iff_lt.mp h,rfl⟩
  rintro ⟨r,h,rfl⟩
  exact ⟨⟨r,rfl⟩,hp h⟩

theorem bounds (hp : StrictMono P) (j : Fin k) :
    j.val ≤ (P j).val ∧ (P j).val ≤ n-k+j.val := by
  have a := card_le_card (show univ.image P ∩ Iio (P j) ⊆ Iio (P j) from inter_subset_right)
  have b := card_le_card (show univ.image P ∩ Ioi (P j) ⊆ Ioi (P j) from inter_subset_right)
  rw [left_part hp, card_image_of_injective _ hp.injective, Fin.card_Iio, Fin.card_Iio] at a
  rw [right_part hp, card_image_of_injective _ hp.injective, Fin.card_Ioi, Fin.card_Ioi] at b
  omega

theorem dim_add (hp : StrictMono P) : dim .upper P + codim P = k*(n-k) := by
  rw [dim,codim,← sum_add_distrib]
  have e (j : Fin k) : (P j).val - j.val + (n-k+j.val-(P j).val) = n-k := by
    have := bounds hp j
    omega
  simp [e]

theorem dim_weight (hp : StrictMono P) :
    dim .upper P + ∑ j : Fin k, j.val = weight P := by
  rw [dim,weight,← sum_add_distrib]
  exact sum_congr rfl fun j _ => Nat.sub_add_cancel (bounds hp j).1

theorem codim_weight (hp : StrictMono P) :
    codim P + weight P = k*(n-k) + ∑ j : Fin k, j.val := by
  have := dim_add hp
  have := dim_weight hp
  omega

theorem card_rows_big (P : Fin k → Fin n) (hp : Function.Injective P) (j : Fin k) :
    (rows .big P j).card = n-k := by
  rw [rows, candidates, card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ hp, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

theorem card_rows_upper (hp : StrictMono P) (j : Fin k) :
    (rows .upper P j).card = (P j).val - j.val := by
  rw [rows,candidates,card_sdiff,left_part hp,card_image_of_injective _ hp.injective,
    Fin.card_Iio,Fin.card_Iio]

theorem card_rows_lower (hp : StrictMono P) (j : Fin k) :
    (rows .lower P j).card = n-k+j.val-(P j).val := by
  rw [rows,candidates,card_sdiff,right_part hp,card_image_of_injective _ hp.injective,
    Fin.card_Ioi,Fin.card_Ioi]
  have := Fintype.card_le_of_injective _ hp.injective
  rw [Fintype.card_fin,Fintype.card_fin] at this
  omega

theorem card_slot (b : Mode) (hp : StrictMono P) :
    Fintype.card (Slot b P) = dim b P := by
  simp only [Slot,Fintype.card_sigma,Fintype.card_coe]
  cases b
  · simp [card_rows_big P hp.injective,dim]
  · exact sum_congr rfl fun j _ => card_rows_upper hp j
  exact sum_congr rfl fun j _ => card_rows_lower hp j

end ThreePlane.Compute.LR.Tangent
