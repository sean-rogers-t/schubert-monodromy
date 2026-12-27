module

public import ThreeGlobal.RealizeOpen
public import ThreeGlobal.RealizeInterval

/-!
# A shear preserving the induced flags

The projection on a column span is intersection with A + M followed
by projection along A. Shears fixing A + M pointwise, and shears
adding vectors in A, leave every such projection unchanged.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Submodule Module

variable {K V ι κ : Type} [Field K] [AddCommGroup V] [Module K V]
  {A M F D : Submodule K V} {v : V} {φ : V →ₗ[K] K} {d : ℕ}

theorem interval_preserved (allow : A ⊔ M ≤ φ.ker ∨ v ∈ A)
    (t : K) (fwd : ∀ w ∈ F, w + t • (φ w • v) ∈ D) : interval A M F ≤ interval A M D := by
  intro x hx
  obtain ⟨h,xm⟩ := hx
  obtain ⟨a,ha,w,hw,rfl⟩ := mem_sup.mp h
  refine ⟨mem_sup.mpr ⟨a-t • (φ w • v),?_,_,fwd w hw,?_⟩,xm⟩
  · apply A.sub_mem ha
    rcases allow with ker|mem
    · have incl : w ∈ A ⊔ M :=
        mem_sup.mpr ⟨-a,A.neg_mem ha,_,xm,neg_add_cancel_left _ _⟩
      rw [LinearMap.mem_ker.mp (ker incl),zero_smul,smul_zero]
      exact A.zero_mem
    exact A.smul_mem _ (A.smul_mem _ mem)
  rw [add_comm w,← add_assoc,sub_add_cancel]

def columnFlag (x : Values K ι κ d) (i : ι) (s : Set κ) :=
  span K ((col x i) '' s)

def induced (A M : ι → Submodule K (Vector K d)) (x : Values K ι κ d)
    (i : ι) (s : Set κ) := interval (A i) (M i) (columnFlag x i s)

variable [DecidableEq ι] {A M : ι → Submodule K (Vector K d)}
  {i : ι} {v : Vector K d} {φ : Vector K d →ₗ[K] K}

theorem induced_le (allow : A i ⊔ M i ≤ φ.ker ∨ v ∈ A i)
    (x : Values K ι κ d) (t : K) (k : ι) (s : Set κ) :
    induced A M x k s ≤ induced A M (x + t • shear κ i v φ x) k s := by
  by_cases ki : k = i
  · subst k
    apply interval_preserved allow t
    intro w hw
    let D := columnFlag (x + t • shear κ i v φ x) i s
    induction hw using span_induction with
    | mem z hz =>
      obtain ⟨j,hj,rfl⟩ := hz
      apply subset_span
      exact ⟨j,hj,by rw [col_add,col_smul,col_shear,ite_eq_left rfl]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,add_smul,smul_add,add_add_add_comm]
      exact D.add_mem ha hb
    | smul a w _ hw =>
      rw [map_smul,smul_assoc a,smul_comm t,← smul_add]
      exact D.smul_mem a hw
  have eq : col (x + t • shear κ i v φ x) k = col x k := by
    funext j
    rw [col_add,col_smul,col_shear,ite_eq_right ki,smul_zero,add_zero]
  unfold induced columnFlag
  rw [eq]

theorem induced_fixed (zero : φ v = 0) (allow : A i ⊔ M i ≤ φ.ker ∨ v ∈ A i)
    (x : Values K ι κ d) (t : K) :
    induced A M (x+t • shear κ i v φ x) = induced A M x := by
  funext k s
  refine le_antisymm ?_ (induced_le allow x t k s)
  have inv := induced_le allow (x + t • shear κ i v φ x) (-t) k s
  rwa [map_add,map_smul,shear_nil i v φ zero,smul_zero,add_zero,neg_smul,
    add_neg_cancel_right] at inv

end ThreePlane.Exchange.Realize
