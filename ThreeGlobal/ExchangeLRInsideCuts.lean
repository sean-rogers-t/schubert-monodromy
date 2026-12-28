module

public import ThreeGlobal.ExchangeLRInsideShape

/-!
# Equivalence of the compressed and original central rank conditions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR Module Matrix
open Diag Slice

variable {ι : Type} {n N j k : ℕ} {v z : VectorZ ι n}

theorem prefix_dim {B : Mat N N} (h : IsUnit B.det) (le : j ≤ N) :
    finrank ℂ (Slice.prefix B j) = j := by
  let f := Fin.castLE le
  have e : B.col '' {i | i.val < j} = Set.range (B.col ∘ f) := by
    ext y
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i.val,hi⟩,rfl⟩,
      by rintro ⟨i,rfl⟩; exact ⟨f i,i.isLt,rfl⟩⟩
  have hi := Matrix.linearIndependent_cols_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det B).mpr h)
  rw [Slice.prefix,e,finrank_span_eq_card (hi.comp f (Fin.castLE_injective _)),Fintype.card_fin]

theorem prefix_mono (B : Mat N N) (le : j ≤ k) :
    Slice.prefix B j ≤ Slice.prefix B k :=
  Submodule.span_mono (Set.image_mono fun _ h => lt_of_lt_of_le h le)

private theorem drop {B : Mat N N} (h : IsUnit B.det) (H : Plane N) (jk : j ≤ k) (kn : k ≤ N) :
    finrank ℂ ↥(H ⊓ Slice.prefix B k) + j ≤ finrank ℂ ↥(H ⊓ Slice.prefix B j) + k := by
  have a := Submodule.finrank_mono (sup_le_sup (le_refl H) (prefix_mono B jk))
  have b := Submodule.finrank_sup_add_finrank_inf_eq H (Slice.prefix B j)
  have c := Submodule.finrank_sup_add_finrank_inf_eq H (Slice.prefix B k)
  rw [prefix_dim h (jk.trans kn)] at b
  rw [prefix_dim h kn] at c
  omega

private theorem automatic {B : Mat N N} (h : IsUnit B.det) (H : Plane N) (le : j ≤ N) :
    finrank ℂ H + j ≤ finrank ℂ ↥(H ⊓ Slice.prefix B j) + N := by
  have a := Submodule.finrank_le (H ⊔ Slice.prefix B j)
  have b := Submodule.finrank_sup_add_finrank_inf_eq H (Slice.prefix B j)
  rw [prefix_dim h le] at b
  rw [finrank_pi,Fintype.card_fin] at a
  omega

def marks (v z : VectorZ ι n) (F : ι → Mat N N) (H : Plane N) : Prop :=
  ∀ i (t : Fin (n+1)), (z (some (i,t))).toNat ≤
    finrank ℂ ↥(H ⊓ Slice.prefix (F i) (v (some (i,t))).toNat)

theorem cuts_iff_marks (hv : Increasing v) (hz : Valid v z) {F : ι → Mat N N}
    (hF : Tangent.Free F) (sz : height v = N) {H : Plane N} (hH : finrank ℂ H = height z) :
    cuts F (compress v z) (width v z) H ↔ marks v z F H := by
  have dims := hz.box
  constructor
  · intro h i t
    by_cases e : (z (some (i,t))).toNat = 0
    · rw [e]
      exact Nat.zero_le _
    have high : (z (some (i,t))).toNat ≤ height z := Int.toNat_le_toNat (hz.2.center i t)
    let j : Fin (height z) := ⟨(z (some (i,t))).toNat - 1,by omega⟩
    have eq : j.val+1 = (z (some (i,t))).toNat := Nat.sub_add_cancel (by omega)
    have le : prescribedPivots (width v z) (compress v z i) j ≤ (v (some (i,t))).toNat := by
      have := compress_le v z i j t (by omega)
      unfold prescribedPivots
      omega
    exact eq.symm.trans_le ((h i j).trans (Submodule.finrank_mono (inf_le_inf le_rfl
      (prefix_mono (F i) le))))
  intro h i j
  by_cases zero : compress v z i j = 0
  · have a := automatic (unit hF i) H (j := width v z + (j.val+1)) (by omega)
    rw [hH] at a
    have e : prescribedPivots (width v z) (compress v z i) j = width v z + (j.val+1) := by
      unfold prescribedPivots
      rw [zero,Nat.sub_zero]
    rw [e]
    omega
  obtain ⟨t,lt,eq⟩ := witness v z i j (Nat.pos_of_ne_zero zero)
  have top : (v (some (i,t))).toNat ≤ N := sz ▸ Int.toNat_le_toNat (hv.center i t)
  have l := h i t
  have low := hz.fits.bound i j
  let b := prescribedPivots (width v z) (compress v z i) j
  have eb : b = width v z + (j.val+1) - compress v z i j := rfl
  have d := drop (unit hF i) H (j := b) (by omega) top
  change j.val + 1 ≤ finrank ℂ ↥(H ⊓ Slice.prefix (F i) b)
  omega

end ThreePlane.Exchange.Algorithm.Inside
