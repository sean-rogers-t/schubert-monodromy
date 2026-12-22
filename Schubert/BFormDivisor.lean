module

public import Schubert.BFormMark
public import Schubert.BFormDegree

@[expose] public section

/-! # A canonical divisor on the actual incidence curve -/

noncomputable section
namespace Schubert.BForm
open Filter Topology Module BGen BVal PenFlag OneInput BCut Global Intrinsic
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

def divisor {Y : Type} (R T : Set Y) (y : Y) : ℤ :=
  (if y ∈ R then 1 else 0) - 2 * (if y ∈ T then 1 else 0)

theorem divisor_sum {Y : Type} (R T : Set Y) (r : R.Finite) (t : T.Finite) :
    Function.HasFiniteSupport (divisor R T) ∧
    (∑ᶠ y, divisor R T y) = (R.ncard : ℤ) - 2 * T.ncard := by
  have sub : Function.support (divisor R T) ⊆ R ∪ T := by
    intro y hy
    by_contra bad
    simp only [Set.mem_union,not_or] at bad
    exact hy (by simp [divisor,bad.1,bad.2])
  have h := r.union t
  have sr : h.toFinset.filter (· ∈ R) = r.toFinset := by
    ext x; simp; exact Or.inl
  have st : h.toFinset.filter (· ∈ T) = t.toFinset := by
    ext x; simp; exact Or.inr
  refine ⟨h.subset sub,?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s:=h.toFinset)
    (fun y hy => h.mem_toFinset.mpr (sub hy))]
  simp only [divisor,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,sr,st,
    Set.ncard_eq_toFinset_card R r,Set.ncard_eq_toFinset_card T t]

theorem divisor_degree (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β) (S : Slice P i) :
    Function.HasFiniteSupport (divisor (ram P) (cut P S.T)) ∧
    (∑ᶠ y, divisor (ram P) (cut P S.T) y) = ((branchValues P).ncard : ℤ) -
      2 * Presentation.number (Fintype.card α) (Fintype.card β) a := by
  obtain ⟨fin,num⟩ := ram_count H
  have eq := divisor_sum _ _ fin S.finite
  rwa [num,S.count,qi _ _ pos cap i] at eq

theorem differential (A : Frames P) (ψ : Wedge P) (S : Slice P i)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (C : Clean P) (sm : Smooth P)
    (D : ∀ y : Total P, Disk y (index y))
    (same : ∀ y, ∀ᶠ t in 𝓝 (0:ℂ), (A y).e.symm t = (D y).Y t) :
    HasOrder (fun y => (A y).e) (angular A ψ.ψ (mark S)) (divisor (ram P) (cut P S.T)) := by
  intro y
  let B := D y
  obtain ⟨e⟩ := orientation P pos cap total
  obtain ⟨M⟩ := B.data.lift_marks C
  let w (t : ℂ) := M.m t i
  have wm : ∀ᶠ t in 𝓝 (0:ℂ), (w t : V α β) ∈ plane ((A y).e.symm t) := by
    filter_upwards [M.mm i,same y] with t ht h
    rw [h]
    exact ht
  have live := (M.det_order C sm ψ e (by unfold index; split <;> simp)
    B.g B.affine B.param).1
  have hl := M.mark_order C cap (tot pos total i) live i S
  have hv : ∀ᶠ t in 𝓝 (0:ℂ), (w t : V α β) ∈ underlying (B.g (t ^ index y)).val i := by
    filter_upwards [B.param,M.mm i] with t h ht
    rw [← h]
    exact original_mem P (B.Y t) (C.lines (relax P (B.Y t))) i _ ht (w t).property
  have hr := ψ.order B.g B.affine (index y) (by unfold index; split <;> decide) w
    (M.am i) (C.outside (relax P (B.Y 0)) (M.mem i) (M.ne i)) hv
  obtain ⟨u,au,nu,h⟩ := local_angular A ψ S C y w (M.am i) wm hr hl
  refine ⟨u,au,nu,?_⟩
  have eq : (((index y - 1 : ℕ) : ℤ) -
      2 * (if B.Y 0 ∈ cut P S.T then (1 : ℕ) else 0)) = divisor (ram P) (cut P S.T) y := by
    rw [B.atZero]
    simp only [index,divisor]
    split_ifs <;> decide
  rw [eq] at h
  exact h

end Schubert.BForm
