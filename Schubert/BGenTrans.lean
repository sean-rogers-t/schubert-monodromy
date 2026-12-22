module

public import Schubert.BGenMarks
public import Schubert.BCutAux
public import Schubert.BValPlucker
public import Schubert.UnmarkedJacobianRegular

@[expose] public section

/-! # Transversality of actual auxiliary sections detects their first derivatives -/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical

variable {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    {a : ι → ℕ} {i : ι} {P : Flag ℂ α β a i}
    {Y : ℂ → Total P} {n : ℕ} {D : GraphData Y n}

omit [Fintype ι] in
theorem rb (cap : ∀ j, a j ≤ Fintype.card β) (i j : ι) :
    reduced a i j ≤ Fintype.card β := by
  unfold reduced
  have := cap j
  split <;> omega

theorem tot (pos : ∀ j, 0 < a j) (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β :=
  (reduced_sum pos i).trans total

namespace Marks
variable (M : Marks D)

omit [Fintype ι] in
theorem transverse_test {c : κ → ℕ} {U : κ → Submodule ℂ (V α β)}
    (ct : Counted c U) (cap : ∀ j, c j ≤ Fintype.card β)
    (total : ∑ j, c j = Fintype.card α * Fintype.card β)
    (h : ∀ j, Meets (plane (Y 0)) (U j))
    (mv : ∃ x, D.Q 0 (deriv D.G 0 x) ≠ 0) :
    ∃ j x, x ≠ 0 ∧ D.G 0 x ∈ U j ∧
      deriv D.G 0 x ∉ plane (Y 0) ⊔ U j := by
  let H := plane (Y 0)
  have dim : finrank ℂ (V α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (j) : finrank ℂ (U j) + c j = Fintype.card β + 1 := by
    rw [ct.dim]
    have := cap j
    omega
  have sol : finrank ℂ H = Fintype.card α := (relax P (Y 0)).property.1
  let S : Solutions (Fintype.card α) U := ⟨H,sol,h⟩
  have inj := ((line_regular_iff dim sol rank total h).mp ⟨ct.lines S,ct.regular S⟩).injective
  let A : Velocity H := H.mkQ.comp ((deriv D.G 0).toLinearMap.comp (D.L.toLinearMap.comp H.subtype))
  by_contra! all
  have zero : A = 0 := by
    apply inj
    rw [map_zero]
    funext j
    apply LinearMap.ext
    intro x
    change (H ⊔ U j : Submodule ℂ (V α β)).mkQ (deriv D.G 0 (D.L x.val)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have eg : D.G 0 (D.L x.val) = x.val := by
      have hx : x.val ∈ LinearMap.range (D.G 0).toLinearMap := D.ran.self_of_nhds.symm ▸ x.property.1
      obtain ⟨y,hy⟩ := hx
      change D.G 0 y = x.val at hy
      rw [← hy,D.left]
    by_cases e : D.L x.val = 0
    · rw [e,map_zero]
      exact Submodule.zero_mem _
    exact all j (D.L x.val) e (eg.symm ▸ x.property.2)
  obtain ⟨x,hx⟩ := mv
  have mem : D.G 0 x ∈ plane (Y 0) := D.ran.self_of_nhds ▸
    (show D.G 0 x ∈ LinearMap.range (D.G 0).toLinearMap from ⟨x,rfl⟩)
  have he := DFunLike.congr_fun zero (⟨_,mem⟩ : H)
  change H.mkQ (deriv D.G 0 (D.L (D.G 0 x))) = 0 at he
  rw [D.left] at he
  have ht : deriv D.G 0 x ∈ H := (Submodule.Quotient.mk_eq_zero _).mp he
  exact hx (LinearMap.mem_ker.mp (D.kernel.symm ▸ ht))

omit [Fintype ι] in
theorem spans (C : Clean P) (j : ι) (x : E α) (hx : D.G 0 x ∈ W P j) :
    ∃ r : ℂ, r • M.v 0 j = x ∧ r • (M.m 0 j : V α β) = D.G 0 x := by
  have mem : D.G 0 x ∈ plane (Y 0) := D.ran.self_of_nhds ▸
    (show D.G 0 x ∈ LinearMap.range (D.G 0).toLinearMap from ⟨x,rfl⟩)
  obtain ⟨r,hr⟩ := normal_eq (S:=plane (Y 0) ⊓ W P j)
    ⟨M.mem j,(M.m 0 j).property⟩ (M.ne j) (C.lines (relax P (Y 0)) j) (D.G 0 x) ⟨mem,hx⟩
  exact ⟨r,D.inj 0 (by rw [map_smul,(M.gv j).self_of_nhds,hr]),hr⟩

omit [Fintype ι] in
theorem tangent_in (C : Clean P) (j : ι) (x : E α) (hx : D.G 0 x ∈ W P j)
    (T : Submodule ℂ (V α β)) (hc : (M.c 0 j : V α β) ∈ T) :
    deriv D.G 0 x ∈ plane (Y 0) ⊔ T := by
  obtain ⟨r,rfl,_⟩ := M.spans C j x hx
  rw [map_smul]
  apply Submodule.smul_mem
  have hh := (M.along j).self_of_nhds.1
  rw [eq_sub_iff_add_eq.mpr hh.symm]
  apply Submodule.sub_mem
  · exact (le_sup_right : T ≤ plane (Y 0) ⊔ T) hc
  apply (le_sup_left : plane (Y 0) ≤ plane (Y 0) ⊔ T)
  rw [← D.ran.self_of_nhds]
  exact ⟨_,rfl⟩

theorem plucker_test (C : Clean P)
    (cap : ∀ j, a j ≤ Fintype.card β) (hm : 0 < Fintype.card β)
    (num : ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β)
    {T : Submodule ℂ (V α β)} (ct : Counted (BCut.add (reduced a i)) (BCut.insert (W P) T))
    (ht : M.tangent 0 ≠ 0) (hit : Meets (plane (Y 0)) T) :
    finrank ℂ (plane (Y 0) ⊓ T : Submodule ℂ (V α β)) = 1 ∧
      ∃ x, x ≠ 0 ∧ D.G 0 x ∈ T ∧ deriv D.G 0 x ∉ plane (Y 0) ⊔ T := by
  have h (j) : Meets (plane (Y 0)) (BCut.insert (W P) T j) := by
    cases j with
    | none => exact hit
    | some j => exact (relax P (Y 0)).property.2 j
  have bound (j) : BCut.add (reduced a i) j ≤ Fintype.card β := by
    cases j with
    | none => exact hm
    | some j => exact rb cap i j
  have total : ∑ j, BCut.add (reduced a i) j = Fintype.card α * Fintype.card β := by
    rw [Fintype.sum_option,add_comm]
    exact num
  refine ⟨ct.lines ⟨_,(relax P (Y 0)).property.1,h⟩ none,?_⟩
  obtain ⟨j,x,nx,hx,bad⟩ := transverse_test ct bound total h (M.moving C ht)
  cases j with
  | none => exact ⟨x,nx,hx,bad⟩
  | some j => exact (bad (M.tangent_in C j x hx _ (M.c 0 j).property)).elim

theorem hyper_test (C : Clean P)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (num : ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β)
    (j : ι) (small : reduced a i j < Fintype.card β)
    {T : Submodule ℂ (V α β)} (le : T ≤ W P j)
    (ct : Counted (raiseAt (reduced a i) j) (Function.update (W P) j T))
    (ht : M.tangent 0 ≠ 0) (hit : Meets (plane (Y 0)) T) :
    (M.c 0 j : V α β) ∉ T := by
  have h (l) : Meets (plane (Y 0)) (Function.update (W P) j T l) := by
    by_cases e : l = j
    · subst l; rwa [Function.update_self]
    rw [Function.update_of_ne e]
    exact (relax P (Y 0)).property.2 l
  have bound (l) : raiseAt (reduced a i) j l ≤ Fintype.card β := by
    unfold raiseAt
    split
    · subst l; exact small
    exact rb cap i l
  intro hc
  obtain ⟨l,x,_,hx,bad⟩ := transverse_test ct bound ((raise_sum _ _).trans num) h (M.moving C ht)
  by_cases e : l = j
  · subst l
    rw [Function.update_self] at hx bad
    exact bad (M.tangent_in C j x (le hx) T hc)
  rw [Function.update_of_ne e] at hx bad
  exact bad (M.tangent_in C l x hx _ (M.c 0 l).property)

end Marks
end Schubert.BGen
