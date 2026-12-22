module

public import Schubert.GrassGraph
public import Schubert.Incidence
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Simultaneous quotient by the prescribed points

A splitting displays the span of the prescribed points as the kernel of
the first projection. The other inputs may lift their projections in
different ways. They need only miss this kernel. The inverse on solution
planes is the full inverse image.
-/

noncomputable section
namespace Schubert.Maximal
open Module GrassGraph

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {M : ι → Prop}
  (e : V ≃ₗ[K] W × ({i // M i} → K))
  (P : ι → Submodule K V)

open scoped Classical in
def axis (j : {i // M i}) : V := e.symm (0, Pi.single j 1)

theorem axis_ne (j : {i // M i}) : axis e j ≠ 0 := by
  classical
  intro h
  have eq := congrArg (fun x => (e x).2 j) h
  simp [axis] at eq

theorem proj_axis (j : {i // M i}) : proj e (axis e j) = 0 := by
  rw [proj_apply,axis,e.apply_symm_apply]

theorem onto : Function.Surjective (proj e) :=
  fun x => ⟨incl e 0 x,proj_incl _ _ _⟩

def Prescribed : Prop :=
  ∀ j : {i // M i}, P j.val = Submodule.span K {axis e j}

def Avoids : Prop :=
  ∀ j : {i // ¬ M i}, Disjoint (P j.val) (LinearMap.ker (proj e))

def reduced (j : {i // ¬ M i}) : Submodule K W := (P j.val).map (proj e)

variable [Fintype ι] [DecidablePred M]

theorem ker_le_iff (U : Submodule K V) :
    LinearMap.ker (proj e) ≤ U ↔ ∀ j : {i // M i}, axis e j ∈ U := by
  classical
  refine ⟨fun h j => h (LinearMap.mem_ker.mpr (proj_axis e j)), ?_⟩
  intro h x hx
  have hx' : (e x).1 = 0 := hx
  have decomp : x = ∑ j : {i // M i}, (e x).2 j • axis e j := by
    apply e.injective
    rw [map_sum]
    simp only [axis, map_smul, e.apply_symm_apply]
    apply Prod.ext
    · simp [Prod.fst_sum, hx']
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [decomp]
  exact Submodule.sum_mem _ fun j _ => U.smul_mem _ (h j)

theorem fixed (h : Prescribed e P) (H : Submodule K V) :
    LinearMap.ker (proj e) ≤ H ↔ ∀ j : {i // M i}, Meets H (P j.val) := by
  rw [ker_le_iff]
  exact forall_congr' fun j => by
    rw [h j,meets_line_iff H (axis_ne e j),Submodule.span_singleton_le_iff_mem]

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem ker_rank : finrank K (LinearMap.ker (proj e)) = Fintype.card {i // M i} := by
  have dim := e.finrank_eq
  rw [finrank_prod,finrank_pi] at dim
  have h := (proj e).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto e),finrank_top,dim] at h
  exact Nat.add_left_cancel h

def solutionEquiv (h : Prescribed e P) (d : Avoids e P)
    {n n' : ℕ} (size : n = n' + Fintype.card {i // M i}) :
    Solutions n P ≃ Solutions n' (reduced e P) where
  toFun H := by
    have c := (fixed e P h H.val).mpr (fun j => H.property.2 j.val)
    refine ⟨H.val.map (proj e), ?_,fun j => (meets_map_iff _ c (d j)).mpr (H.property.2 _)⟩
    have dim := plane_dimension _ c
    rw [H.property.1,ker_rank e] at dim
    exact Nat.add_right_cancel (dim.trans size)
  invFun T := by
    refine ⟨T.val.comap (proj e), ?_, ?_⟩
    · rw [← plane_dimension _ (LinearMap.ker_le_comap _),ker_rank,
        Submodule.map_comap_eq_of_surjective (onto e),T.property.1]
      exact size.symm
    intro i
    by_cases hi : M i
    · exact (fixed e P h _).mp (LinearMap.ker_le_comap _) ⟨i,hi⟩
    · apply (meets_map_iff _ (LinearMap.ker_le_comap _) (d ⟨i,hi⟩)).mp
      rw [Submodule.map_comap_eq_of_surjective (onto e)]
      exact T.property.2 ⟨i,hi⟩
  left_inv H := Subtype.ext (Submodule.comap_map_eq_self
    ((fixed e P h H.val).mpr (fun j => H.property.2 j.val)))
  right_inv T := Subtype.ext (Submodule.map_comap_eq_of_surjective (onto e) T.val)

end Schubert.Maximal
