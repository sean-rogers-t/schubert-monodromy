module

public import Schubert.MixedPattern

@[expose] public section

/-! # Mixed tail spaces

For one input, coordinates outside the assigned colors are free.
At each of the two special marks, make its selected coordinate a
scalar multiple of the missing color. All other assigned coordinates
still vanish. Rank-nullity gives the prescribed number of free columns.
-/

noncomputable section
namespace Schubert.Fold
open Module Matrix Finset Cyclic

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq ι] {a : ι → ℕ}

/-- A coordinate system with one potential pivot outside its tested rows. -/
theorem shear_tail {n : ℕ} (c : Fin n ↪ β) (t : β) (r : β → K)
    (h : t ∉ Set.range c ∨ r = 0) :
    ∃ B : Matrix β (Fin (Fintype.card β - n)) K, Function.Injective B.mulVec ∧
      ∀ z, z ∈ LinearMap.range B.mulVecLin ↔ ∀ b ∈ Set.range c, z b = r b * z t := by
  classical
  let Q : (β → K) →ₗ[K] Fin n → K := {
    toFun := fun z j => z (c j) - r (c j) * z t
    map_add' := by intro x y; funext j; simp [mul_add,add_sub_add_comm]
    map_smul' := by intro x y; funext j; simp [mul_sub,mul_left_comm] }
  have sur : Function.Surjective Q := by
    intro y
    let z := Function.extend c y (fun _ => 0)
    have eq (j : Fin n) : z (c j) = y j := c.injective.extend_apply _ _ _
    refine ⟨z,?_⟩
    funext j
    change z (c j) - r (c j) * z t = y j
    rcases h with miss | hr
    · have zero : z t = 0 := Function.extend_apply' _ _ _ miss
      rw [eq,zero,mul_zero,sub_zero]
    · rw [eq,hr,Pi.zero_apply,zero_mul,sub_zero]
  have size : finrank K (Fin (Fintype.card β - n) → K) = finrank K (LinearMap.ker Q) := by
    have rk := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin] at rk
    rw [finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ size
  let f := (LinearMap.ker Q).subtype.comp e.toLinearMap
  have ef : f.toMatrix'.mulVecLin = f := by simp
  refine ⟨f.toMatrix',?_,?_⟩
  · rw [funext (LinearMap.toMatrix'_mulVec f)]
    exact (LinearMap.ker Q).subtype_injective.comp e.injective
  · intro z
    rw [ef,show LinearMap.range f = LinearMap.ker Q by simp [f,LinearMap.range_comp],
      LinearMap.mem_ker]
    constructor
    · rintro hz _ ⟨j,rfl⟩
      exact sub_eq_zero.mp (congrFun hz j)
    · intro hz
      exact funext fun j => sub_eq_zero.mpr (hz _ ⟨j,rfl⟩)

namespace Pattern
variable (P : Pattern K α β a)

/-- The opposite pivot at either selected mark is a missing color. -/
def donor (s : ι) : β := if s = P.i then P.q else P.p

def ratio (s : ι) (b : β) : K :=
  if s = P.i ∨ s = P.j then (P.A *ᵥ P.v s) b / (P.A *ᵥ P.v s) (P.donor s) else 0

theorem donor_ne {s : ι} (hs : s = P.i ∨ s = P.j) :
    (P.A *ᵥ P.v s) (P.donor s) ≠ 0 := by
  unfold donor
  split
  · exact P.second_ne hs
  · exact P.first_ne hs

abbrev Tails (K β : Type*) [Fintype β] (a : ι → ℕ) :=
  ∀ i, Matrix β (Fin (Fintype.card β - a i)) K

structure TailData (B : Tails K β a) : Prop where
  injective : ∀ s, Function.Injective (B s).mulVec
  range : ∀ s z, z ∈ LinearMap.range (B s).mulVecLin ↔
    ∀ b, s ∈ row P.color b → z b = P.ratio s b * z (P.donor s)

theorem tails_exist : ∃ B : Tails K β a, P.TailData B := by
  have hyp (s : ι) : P.donor s ∉ Set.range (P.color s) ∨ P.ratio s = 0 := by
    by_cases hs : s = P.i ∨ s = P.j
    · left
      rw [← mem_row]
      rcases hs with rfl | rfl
      · simpa [donor] using P.exchange.cross_left
      · simpa [donor,P.exchange.marks.symm] using P.exchange.cross_right
    · right
      exact funext fun b => by simp [ratio,hs]
  choose B inj ran using fun s => shear_tail _ _ _ (hyp s)
  refine ⟨B,inj,fun s z => ?_⟩
  simp only [ran,mem_row]

theorem ratio_on_row {s : ι} {b : β} (mem : s ∈ row P.color b) :
    (P.A *ᵥ P.v s) b = P.ratio s b * (P.A *ᵥ P.v s) (P.donor s) := by
  by_cases hs : s = P.i ∨ s = P.j
  · rw [ratio,ite_eq_left hs,div_mul_cancel₀ _ (P.donor_ne hs)]
  rw [ratio,ite_eq_right hs,zero_mul]
  by_cases bp : b = P.p
  · subst b
    exact (P.first s).mpr (mem_erase.mpr ⟨fun e => hs (.inl e),mem⟩)
  by_cases bq : b = P.q
  · subst b
    exact (P.second s).mpr (mem_erase.mpr ⟨fun e => hs (.inr e),mem⟩)
  change P.A b ⬝ᵥ _ = _
  rw [P.rest b bp bq,zero_dotProduct]

end Pattern
end Schubert.Fold
