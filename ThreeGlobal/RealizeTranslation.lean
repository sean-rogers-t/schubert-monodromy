module

public import ThreeGlobal.RealizeShear
import Mathlib.Tactic.Abel

/-!
# Shears give independent translations of the columns

A functional can annihilate v and all but one column simultaneously.
Varying the exceptional column along a line permits interpolation even
when the chosen functional initially vanishes on that column too.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule MvPolynomial

variable {K U ι κ : Type} [Field K] {d : ℕ}

def Translation (P : MvPolynomial U K) (z : U → K) : Prop :=
  ∀ (x : U → K) (c : K), eval (x+c • z) P = eval x P

theorem Translation.add {P : MvPolynomial U K} {z w : U → K}
    (hz : Translation P z) (hw : Translation P w) : Translation P (z+w) := by
  intro x c
  rw [smul_add,← add_assoc,hw,hz]

theorem Translation.smul {P : MvPolynomial U K} {z : U → K}
    (hz : Translation P z) (a : K) : Translation P (a • z) := by
  intro x c
  rw [smul_smul,hz]

theorem Translation.transport {P : MvPolynomial U K} {z : U → K}
    {T : (U → K) →ₗ[K] (U → K)} (hz : Translation P z)
    (h : LineInvariant P T) (nil : ∀ x, T (T x) = 0) : Translation P (T z) := by
  intro x c
  have once (y : U → K) : eval (y+T y) P = eval y P := by simpa only [one_smul] using h y 1
  have remove : eval (x-T x) P = eval x P := by simpa only [sub_eq_add_neg,neg_one_smul] using h x (-1)
  have eq := once (x-T x+c • z)
  rw [hz (x-T x),remove,map_add,map_sub,nil,sub_zero,map_smul] at eq
  rw [show x-T x+c • z+(T x+c • T z) = x+c • T z+c • z by abel,hz] at eq
  exact eq

variable [Fintype κ] [DecidableEq κ]

theorem column_functional (small : Fintype.card κ < d)
    (x : Values K ι κ d) (i : ι) (j : κ) (v : Vector K d) :
    ∃ (φ : Vector K d →ₗ[K] K) (u : Vector K d), φ v = 0 ∧ φ u ≠ 0 ∧
      ∀ l, l ≠ j → φ (col x i l) = 0 := by
  classical
  let a (l : κ) := if l = j then v else col x i l
  let M := span K (Set.range a)
  have dim : finrank K M < d := by
    have bound := finrank_span_le_card (R := K) (Set.range a)
    rw [Set.toFinset_card] at bound
    exact lt_of_le_of_lt (bound.trans (Fintype.card_range_le a)) small
  have lt : M < ⊤ := lt_top_iff_ne_top.mpr fun eq => by
    rw [eq,finrank_top,finrank_pi,Fintype.card_fin] at dim
    exact (lt_irrefl _ dim)
  obtain ⟨φ,ne,kill⟩ := M.exists_le_ker_of_lt_top lt
  have vanish (l : κ) : φ (a l) = 0 :=
    LinearMap.mem_ker.mp (kill (subset_span (Set.mem_range_self l)))
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬∀ u, φ u = 0 from fun h => ne (LinearMap.ext h))
  exact ⟨φ,u,by simpa [a] using vanish j,hu,fun l lj => by simpa [a,lj] using vanish l⟩

variable [DecidableEq ι] [Infinite K]

theorem translation_of_shear {P : MvPolynomial (Entry ι κ d) K}
    {i : ι} {v : Vector K d} (small : Fintype.card κ < d)
    (fix : ∀ φ : Vector K d →ₗ[K] K, φ v = 0 → LineInvariant P (shear κ i v φ))
    (j : κ) : Translation P (bump i j v) := by
  intro x c
  obtain ⟨φ,u,hv,hu,vanish⟩ := column_functional small x i j v
  let p := Polynomial.C (φ (col x i j)) + Polynomial.X * Polynomial.C (φ u)
  have pe (t : K) : p.eval t = φ (col x i j)+t*φ u := by
    unfold p
    rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  have ne : p ≠ 0 := by
    intro z
    have zero := pe 0
    have one := pe 1
    rw [z,Polynomial.eval_zero,zero_mul,add_zero] at zero
    rw [z,Polynomial.eval_zero,one_mul,← zero,zero_add] at one
    exact hu one.symm
  apply line_continuation P _ _ (bump i j u) (bump i j u) ne
  intro t ht
  have eq := fix φ hv (x+t • bump i j u) (c*(p.eval t)⁻¹)
  rw [map_add,map_smul,shear_single v vanish,shear_bump,smul_smul,
    ← add_smul,← pe,smul_smul,inv_mul_cancel_right₀ ht] at eq
  rw [add_right_comm]
  exact eq

end ThreePlane.Exchange.Realize
