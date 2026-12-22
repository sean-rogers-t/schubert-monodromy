module

public import Schubert.StaircaseCode

@[expose] public section

/-!
# Minimum supports of a generic input and its tail

The only field restriction in the matrix argument is algebraic
independence of all the entries. Here it is applied to complex
frames independent over the rationals, including maximal weights.
-/

noncomputable section
namespace Schubert.Staircase
open FrameMap Matrix Module
open scoped Classical

variable {k m s : ℕ} {a : Fin s → ℕ} (hk : 0 < k) (cap : ∀ i, a i ≤ m)
  (y : Target ℂ (Fin k) (Fin m) (fun j => Fintype.card (Fin m) - a j))
  (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y)) (i : Fin s)

include hy

include hk in
theorem frameCode_inj : Function.Injective (frameCode y i) :=
  (flatten k m).injective.comp (generic_frame_injective (by simpa using hk) y hy i)

include hk in
theorem firstCol_out : firstCol y i ∉ tail y i := by
  rintro ⟨t,h⟩
  have e : ((0,t) : ℂ × _) = (1,0) := frameCode_inj hk y hy i h
  exact zero_ne_one (congrArg Prod.fst e)

include hk cap in
theorem fixed_dim : finrank ℂ (fixed y i) = m + 1 - a i := by
  rw [fixed_range,LinearMap.finrank_range_of_inj (frameCode_inj hk y hy i),
    finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,Fintype.card_fin]
  have := cap i
  omega

include hk in
theorem tail_dim : finrank ℂ (tail y i) = m - a i := by
  have inj : Function.Injective (tailCode y i) := by
    intro u v h
    have e : ((0,u) : ℂ × _) = (0,v) := frameCode_inj hk y hy i h
    exact congrArg Prod.snd e
  rw [tail,LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_fin,Fintype.card_fin]

include cap in
theorem fixed_mds (x : Fin (k+m) → ℂ) (hx : x ∈ fixed y i) (nx : x ≠ 0) :
    k + a i ≤ (Finset.univ.filter fun r => x r ≠ 0).card := by
  rw [fixed_range] at hx
  obtain ⟨⟨c,t⟩,rfl⟩ := hx
  rw [← frameMatrix_mul] at nx ⊢
  have h := matrix_distance _ (independent_matrix y i hy) _ nx
  have rank : Fintype.card (Fin (Fintype.card (Fin m) - a i)) = m - a i := by simp
  rw [Fintype.card_option,Fintype.card_fin (k+m),rank] at h
  have := cap i
  omega

include cap in
theorem tail_mds (x : Fin (k+m) → ℂ) (hx : x ∈ tail y i) (nx : x ≠ 0) :
    k + a i + 1 ≤ (Finset.univ.filter fun r => x r ≠ 0).card := by
  obtain ⟨t,rfl⟩ := hx
  rw [← tailMatrix_mul] at nx ⊢
  have h := matrix_distance _ (independent_tail y i hy) _ nx
  have rank : Fintype.card (Fin (Fintype.card (Fin m) - a i)) = m - a i := by simp
  rw [Fintype.card_fin (k+m),rank] at h
  have := cap i
  omega

end Schubert.Staircase
