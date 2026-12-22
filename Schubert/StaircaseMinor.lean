module

public import Schubert.DenseFrameRank

@[expose] public section

/-!
# A distance bound for matrices of independent entries

Every square row minor using all columns is invertible. A nonzero
image therefore has fewer zero coordinates than there are columns.
-/

noncomputable section
namespace Schubert.Staircase
open FrameMap Matrix Finset

variable {K R J k : Type} [Field K] [Field k] [Algebra k K] [Fintype J]

theorem minor_injective (M : Matrix R J K)
    (hm : AlgebraicIndependent k (fun p : R × J => M p.1 p.2)) (e : J ↪ R) :
    Function.Injective (fun x => (M *ᵥ x) ∘ e) := by
  classical
  have inj : Function.Injective (fun p : J × J => (e p.1, p.2)) := by
    intro p q h
    exact Prod.ext (e.injective (congrArg (fun z : R × J => z.1) h))
      (congrArg (fun z : R × J => z.2) h)
  let A : Matrix J J K := Matrix.of fun i j => M (e i) j
  have hm' := hm.comp _ inj
  have hdet : A.det ≠ 0 := independent_det A hm'
  have eq : (fun x => (M *ᵥ x) ∘ e) = A.mulVec := by
    funext x i
    simp only [Function.comp_apply,mulVec,dotProduct,A,of_apply]
  rw [eq]
  exact Matrix.mulVec_injective_of_det_ne_zero hdet

open scoped Classical in
theorem matrix_distance [Fintype R] (M : Matrix R J K)
    (hm : AlgebraicIndependent k (fun p : R × J => M p.1 p.2))
    (x : J → K) (hx : M *ᵥ x ≠ 0) :
    Fintype.card R + 1 ≤ (univ.filter fun r => (M *ᵥ x) r ≠ 0).card + Fintype.card J := by
  let Z := univ.filter fun r => (M *ᵥ x) r = 0
  have lt : Z.card < Fintype.card J := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β:=↥Z)
      (show Fintype.card J ≤ Fintype.card ↥Z by rw [Fintype.card_coe]; exact h)
    let u : J ↪ R := e.trans ⟨Subtype.val,Subtype.val_injective⟩
    have zero : x = 0 := by
      apply minor_injective M hm u
      dsimp only
      rw [mulVec_zero]
      exact funext fun i => (mem_filter.mp (e i).property).2
    exact hx (by rw [zero,mulVec_zero])
  have cnt := card_filter_add_card_filter_not (s:=univ) (fun r => (M *ᵥ x) r = 0)
  rw [card_univ] at cnt
  change Z.card + (univ.filter fun r => (M *ᵥ x) r ≠ 0).card = Fintype.card R at cnt
  omega

end Schubert.Staircase
