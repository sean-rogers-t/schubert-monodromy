module

public import ThreeGlobal.ExchangeExampleBasis

/-!
# Invariant subspaces of a diagonal matrix

For each surviving coordinate i, subtracting d(k) times the identity
from the diagonal operator kills coordinate k and preserves a nonzero
i-coordinate. Doing this for all k different from i isolates its line.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Matrix Module Finset

variable {N : ℕ} {L : Type} [Field L]

def axes (L : Type) [Field L] (s : Finset (Fin N)) : Sub N L :=
  Submodule.span L (Set.range fun i : s => Pi.single i.val (1 : L))

theorem axes_dim (L : Type) [Field L] (s : Finset (Fin N)) :
    finrank L (axes L s) = s.card := by
  have lin := (Pi.basisFun L (Fin N)).linearIndependent.comp (fun i : s => i.val)
    Subtype.val_injective
  simp only [Function.comp_def,Pi.basisFun_apply] at lin
  rw [axes,finrank_span_eq_card lin,Fintype.card_coe]

theorem mem_axes {s : Finset (Fin N)} {x : Vec N L} :
    x ∈ axes L s ↔ ∀ i ∉ s, x i = 0 := by
  constructor
  · intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      exact Pi.single_eq_of_ne (show i ≠ k.val from fun h => hi (h.symm ▸ k.property)) _
    | zero => rfl
    | add _ _ _ _ p q => rw [Pi.add_apply,p,q,zero_add]
    | smul _ _ _ p => rw [Pi.smul_apply,p,smul_zero]
  intro hx
  have e : x = ∑ i ∈ s, x i • Pi.single i (1 : L) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · intro h
      simp [hx i h]
  rw [e]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem single_mem {s : Finset (Fin N)} (i : Fin N) :
    Pi.single i (1 : L) ∈ axes L s ↔ i ∈ s := by
  constructor
  · intro h
    by_contra hn
    have := mem_axes.mp h i hn
    simp at this
  exact fun h => Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

theorem axes_le {s t : Finset (Fin N)} :
    axes L s ≤ axes L t ↔ s ⊆ t := by
  constructor
  · intro h i hi
    exact (single_mem (L := L) i).mp (h ((single_mem i).mpr hi))
  intro h x hx
  exact mem_axes.mpr fun i hi => mem_axes.mp hx i (fun he => hi (h he))

theorem axes_stable (d : Vec N L) (s : Finset (Fin N))
    (x : Vec N L) (hx : x ∈ axes L s) : diagonal d *ᵥ x ∈ axes L s := by
  apply mem_axes.mpr
  intro i hi
  rw [mulVec_diagonal,mem_axes.mp hx i hi,mul_zero]

private theorem extract {d : Vec N L} (hd : Function.Injective d) {U : Sub N L}
    (h : ∀ x ∈ U, diagonal d *ᵥ x ∈ U) (i : Fin N)
    {x : Vec N L} (hx : x ∈ U) (hn : x i ≠ 0) : Pi.single i (1 : L) ∈ U := by
  have kill (s : Finset (Fin N)) (hi : i ∉ s) :
      ∃ y ∈ U, y i ≠ 0 ∧ ∀ k ∈ s, y k = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hn,by simp⟩
    | @insert k s _ ih =>
      rw [mem_insert,not_or] at hi
      obtain ⟨y,hy,ny,ey⟩ := ih hi.2
      refine ⟨_,U.sub_mem (h y hy) (U.smul_mem (d k) hy),?_,?_⟩
      · rw [Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hd.ne hi.1)) ny
      intro a ha
      rw [Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
      rcases mem_insert.mp ha with rfl | h'
      · exact sub_self _
      rw [ey a h',mul_zero,mul_zero,sub_zero]
  obtain ⟨y,hy,ny,ey⟩ := kill (univ.erase i) (notMem_erase _ _)
  have e : (y i)⁻¹ • y = Pi.single i (1 : L) := by
    funext k
    rw [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    split
    next he => rw [he,inv_mul_cancel₀ ny]
    next he => rw [ey k (mem_erase.mpr ⟨he,mem_univ _⟩),mul_zero]
  exact e ▸ U.smul_mem _ hy

theorem invariant_axes {d : Vec N L} (hd : Function.Injective d) {U : Sub N L}
    (h : ∀ x ∈ U, diagonal d *ᵥ x ∈ U) : ∃ s, U = axes L s := by
  classical
  let s := univ.filter fun i => Pi.single i (1 : L) ∈ U
  refine ⟨s,le_antisymm ?_ ?_⟩
  · intro x hx
    apply mem_axes.mpr
    intro i hi
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,extract hd h i hx hn⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (mem_filter.mp i.property).2

end ThreePlane.Exchange.Four
