module

public import Schubert.PenFlagRead

@[expose] public section

/-!
# Uniform changes of adapted frames

Two sets of frames defining the same flag differ by a change of basis
in each column space. For the moving input this change of basis preserves
the tail. The same operations can therefore be applied to any other
frames without changing their underlying flag.
-/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic Module LinearMap

variable {K W V : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]

private theorem rebase {L M : W →ₗ[K] V} (hl : Function.Injective L)
    (hm : Function.Injective M) (h : range L = range M) :
    ∃ e : W ≃ₗ[K] W, L.comp e.toLinearMap = M := by
  let f := LinearEquiv.ofInjective L hl
  let g := LinearEquiv.ofInjective M hm
  let b := LinearEquiv.ofEq _ _ h.symm
  refine ⟨(g.trans b).trans f.symm,LinearMap.ext fun w => ?_⟩
  exact congrArg Subtype.val (f.apply_symm_apply (b (g w)))

private theorem tail_rebase {L : (K × K × W) →ₗ[K] V} (hl : Function.Injective L)
    {e : (K × K × W) ≃ₗ[K] (K × K × W)}
    (he : range (tail (L.comp e.toLinearMap)) = range (tail L))
    (N : (K × K × W) →ₗ[K] V) :
    range (tail (N.comp e.toLinearMap)) = range (tail N) := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨w,rfl⟩
    have mem : L (e (0,0,w)) ∈ range (tail L) := by
      rw [← he]
      exact ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,congrArg N (hl hu)⟩
  · rintro ⟨w,rfl⟩
    have mem : L (0,0,w) ∈ range (tail (L.comp e.toLinearMap)) := by
      rw [he]
      exact ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,congrArg N (hl hu)⟩

variable {α β ι : Type} [Fintype β] {a : ι → ℕ} {i : ι}
    {x v y w : TgtIdx α β a → K}

private theorem change_columns (h : Adapted i x v) (k : Adapted i y w)
    (same : flagOf i x v h = flagOf i y w k) :
    ∃ C : FrameData K α β a i →ₗ[K] FrameData K α β a i,
      C (readFrames i (Sum.elim x v)) = readFrames i (Sum.elim y w) ∧
      ∀ (x v y w : TgtIdx α β a → K) (h : Adapted i x v),
        C (readFrames i (Sum.elim x v)) = readFrames i (Sum.elim y w) →
          ∃ k : Adapted i y w, flagOf i y w k = flagOf i x v h := by
  obtain ⟨e,he⟩ := rebase h.1 k.1 (congrArg Flag.hi same)
  have ht : range (tail ((extended x v i).comp e.toLinearMap)) =
      range (tail (extended x v i)) := by
    rw [he]
    exact congrArg Flag.lo same.symm
  choose f hf using fun j : {j // j ≠ i} =>
    rebase (h.2 j.val j.property) (k.2 j.val j.property) (congrFun (congrArg Flag.fixed same) j)
  let C : FrameData K α β a i →ₗ[K] FrameData K α β a i :=
    { toFun := fun d => (d.1.comp e.toLinearMap,fun j => (d.2 j).comp (f j).toLinearMap)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨C,Prod.ext he (funext hf),?_⟩
  intro x' v' y' w' h' eq
  have hb : extended y' w' i = (extended x' v' i).comp e.toLinearMap :=
    congrArg Prod.fst eq.symm
  have hc (j : {j // j ≠ i}) :
      frame ((tEquiv (a:=a)).symm y') j.val =
        (frame ((tEquiv (a:=a)).symm x') j.val).comp (f j).toLinearMap :=
    congrFun (congrArg Prod.snd eq.symm) j
  have k' : Adapted i y' w' := by
    constructor
    · rw [hb]
      exact h'.1.comp e.injective
    · intro j hj
      rw [hc ⟨j,hj⟩]
      exact (h'.2 j hj).comp (f ⟨j,hj⟩).injective
  refine ⟨k',Flag.ext ?_ ?_ ?_⟩
  · change range (tail (extended y' w' i)) = _
    rw [hb]
    exact tail_rebase h.1 ht _
  · change range (extended y' w' i) = _
    rw [hb,range_comp_of_range_eq_top _ (range_eq_top.mpr e.surjective)]
    rfl
  · funext j
    change range (frame ((tEquiv (a:=a)).symm y') j.val) = _
    rw [hc,range_comp_of_range_eq_top _ (range_eq_top.mpr (f j).surjective)]
    rfl

/-- Lift a column operation to coefficient tuples. A fixed translation
in the kernel of the reading map also matches all unused entries. -/
theorem change_coefficients (h : Adapted i x v) (k : Adapted i y w)
    (same : flagOf i x v h = flagOf i y w k) :
    ∃ (T : (Coeff α β a → K) →ₗ[K] (Coeff α β a → K)) (c : Coeff α β a → K),
      T (Sum.elim x v) + c = Sum.elim y w ∧
      ∀ (x v : TgtIdx α β a → K) (h : Adapted i x v),
        ∃ (y w : TgtIdx α β a → K) (k : Adapted i y w),
          T (Sum.elim x v) + c = Sum.elim y w ∧ flagOf i y w k = flagOf i x v h := by
  obtain ⟨C,e,hc⟩ := change_columns h k same
  let P := readFrames (K:=K) (α:=α) (β:=β) (a:=a) i
  obtain ⟨S,hs⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr (read_surjective i))
  let T := S.comp (C.comp P)
  let c := Sum.elim y w - T (Sum.elim x v)
  have ht (q) : P (T q) = C (P q) := DFunLike.congr_fun hs (C (P q))
  have hz : P c = 0 := by unfold c; rw [map_sub,ht,show C (P _) = P _ from e,sub_self]
  refine ⟨T,c,add_sub_cancel _ _,?_⟩
  intro x' v' h'
  let z := T (Sum.elim x' v') + c
  have decomp : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    funext j
    cases j <;> rfl
  have pe : C (P (Sum.elim x' v')) = P (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    rw [← decomp]
    unfold z
    rw [map_add,ht,hz,add_zero]
  obtain ⟨k',eq⟩ := hc _ _ _ _ h' pe
  exact ⟨_,_,k',decomp,eq⟩

end Schubert.PenFlag
