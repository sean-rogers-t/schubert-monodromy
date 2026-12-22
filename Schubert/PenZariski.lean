module

public import Schubert.PenZariskiFrames
import Schubert.PenZariskiComplement

@[expose] public section

/-!
# Zariski openness of sets of flags

The quotient test with adapted bases agrees with the ordinary matrix
test on the ambient product of frame spaces restricted by inclusion.
Each matrix can be supplied independently. Only the ranges need to be
nested. All linear coordinate systems on the product give the same test.
-/

noncomputable section
namespace Schubert.PenZariski
open PenFlag FrameMap FrameInputs Intrinsic Module LinearMap MvPolynomial

variable {K α β ι : Type} [Field K] [Fintype β] {a : ι → ℕ} {i : ι}

private theorem lift_columns (L : Frames K α β a i →ₗ[K]
    ((K × K × (Fin (Fintype.card β - a i) → K)) →ₗ[K] Ambient K α β))
    (good : ∀ D : Frames K α β a i, Admissible D → Function.Injective (L D) →
      range (tail (L D)) = range D.1 ∧ range (L D) = range D.2.1) :
    ∃ T : Frames K α β a i →ₗ[K] (Coeff α β a → K),
      ∀ (D : Frames K α β a i) (h : Admissible D), Function.Injective (L D) →
        ∃ (x v : TgtIdx α β a → K) (g : Adapted i x v),
          Sum.elim x v = T D ∧ flagOf i x v g = flag D h := by
  let C : Frames K α β a i →ₗ[K] FrameData K α β a i :=
    { toFun D := (L D,D.2.2)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  let P := readFrames (K:=K) (α:=α) (β:=β) (a:=a) i
  obtain ⟨S,hs⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr (read_surjective i))
  let T := S.comp C
  refine ⟨T,fun D h inj => ?_⟩
  let x := T D ∘ Sum.inl
  let v := T D ∘ Sum.inr
  have split : Sum.elim x v = T D := by funext j; cases j <;> rfl
  have eq : P (Sum.elim x v) = C D := by
    rw [split]
    exact DFunLike.congr_fun hs (C D)
  have hg : extended x v i = L D := congrArg Prod.fst eq
  have hf (j : {j // j ≠ i}) :
      frame ((tEquiv (a:=a)).symm x) j.val = D.2.2 j := congrFun (congrArg Prod.snd eq) j
  have g : Adapted i x v := by
    refine ⟨by rw [hg]; exact inj,fun j hj => ?_⟩
    rw [hf ⟨j,hj⟩]
    exact h.fixed _
  obtain ⟨lo,hi⟩ := good D h inj
  refine ⟨x,v,g,split,PenFlag.Flag.ext ?_ ?_ ?_⟩
  · change range (tail (extended x v i)) = range D.1
    rwa [hg]
  · change range (extended x v i) = range D.2.1
    rwa [hg]
  · funext j
    exact congrArg range (hf j)

variable [Fintype α]

/-- Replace adapted representatives by separate frames for the lower
and upper planes. The full-rank condition on the chosen complementary
columns is ensured by one extra nonzero determinant. -/
theorem matrixOpen_of_openFlags {U : Set (Flag K α β a i)} (u : OpenFlags U) :
    MatrixOpen U := by
  intro J _ e D h hd
  obtain ⟨L,inj,good⟩ := complement D h
  obtain ⟨T,repr⟩ := lift_columns L good
  obtain ⟨x,v,g,hx,hf⟩ := repr D h inj
  obtain ⟨p,hp,ok⟩ := u x v g (hf.symm ▸ hd)
  obtain ⟨q,hq⟩ := pull_linear (T.comp e.symm.toLinearMap) p
  have eq (E : Frames K α β a i) : aeval (e E) q = aeval (T E) p := by
    rw [hq,comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  obtain ⟨r,hr,full⟩ := rank_open (L.comp e.symm.toLinearMap) (e D) (by
    rw [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact inj)
  refine ⟨r*q,by rw [map_mul,eq,← hx]; exact mul_ne_zero hr hp,?_⟩
  intro E k he
  rw [map_mul,eq] at he
  have ki := full (e E) (left_ne_zero_of_mul he)
  rw [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at ki
  obtain ⟨y,w,j,hy,heq⟩ := repr E k ki
  rw [← heq]
  exact ok y w j (by rw [hy]; exact right_ne_zero_of_mul he)

/-- The adapted-frame quotient and the ambient product of matrix
spaces restricted by range inclusion give exactly the same opens. -/
theorem openFlags_iff [Fintype ι] (U : Set (Flag K α β a i)) : OpenFlags U ↔ MatrixOpen U :=
  ⟨matrixOpen_of_openFlags,MatrixOpen.openFlags⟩

end Schubert.PenZariski
