module

public import ThreeGlobal.RealizeSpread
public import ThreeGlobal.RealizeOuterGeometry

/-!
# Recovering the four middle planes from spread columns

The auxiliary basis gives two disjoint embeddings. Column operations
remove the off-diagonal terms from both enlarged planes.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize.Spread

open Matrix ThreePlane.Frame

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n N d t j : ℕ}
    {x : Raw N → L} {w : Aux n N → L}

theorem aux_mulVec (w : Aux n N → L) (a : Fin n → L) (b : Fin (N+N) → L) :
    basis w *ᵥ Fin.append a b = Z w *ᵥ a + U w *ᵥ b := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp only [Z,U,Matrix.submatrix_apply,id_eq,Fin.append_left,Fin.append_right]

theorem aux_unique (hw : AlgebraicIndependent K w)
    {a c : Fin n → L} {b d : Fin (N+N) → L}
    (e : Z w *ᵥ a + U w *ᵥ b = Z w *ᵥ c + U w *ᵥ d) : a = c ∧ b = d := by
  rw [← aux_mulVec,← aux_mulVec] at e
  have g := Matrix.mulVec_injective_of_det_ne_zero (aux_det hw) e
  exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun g (Fin.castAdd (N+N) i),
    funext fun i => by simpa only [Fin.append_right] using congrFun g (Fin.natAdd n i)⟩

theorem inj_U (hw : AlgebraicIndependent K w) : Function.Injective (U w).mulVecLin := by
  intro a b e
  exact (aux_unique hw (congrArg (fun u => Z w *ᵥ 0 + u) e)).2

theorem inj_Z (hw : AlgebraicIndependent K w) : Function.Injective (Z w).mulVecLin := by
  intro a b e
  exact (aux_unique hw (congrArg (fun u => u + U w *ᵥ 0) e)).1

theorem disjoint_UZ (hw : AlgebraicIndependent K w) :
    Disjoint (U w).mulVecLin.range (Z w).mulVecLin.range := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩
  have eq : Z w *ᵥ 0 + U w *ᵥ a = Z w *ᵥ b + U w *ᵥ 0 := by
    rw [Matrix.mulVec_zero,Matrix.mulVec_zero,zero_add,add_zero]
    exact e.symm
  rw [(aux_unique hw eq).2,map_zero]

theorem pair_disjoint (hx : AlgebraicIndependent K x) {i k : Fin 4} (ne : i ≠ k) :
    Disjoint (P x i).mulVecLin.range (P x k).mulVecLin.range := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩
  have eq : P x i *ᵥ a + P x k *ᵥ 0 = P x i *ᵥ 0 + P x k *ᵥ b := by
    rw [Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,zero_add]
    exact e.symm
  rw [((pair_det hx ne).unique eq).1,map_zero]

theorem shear_range (A : Mat L d N) (B : Mat L d n) (X : Mat L n N) :
    (A + B * X).mulVecLin.range ⊔ B.mulVecLin.range =
      A.mulVecLin.range ⊔ B.mulVecLin.range := by
  apply le_antisymm <;> apply sup_le _ le_sup_right
  · rintro _ ⟨v,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨X *ᵥ v,rfl⟩,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,add_mulVec,Matrix.mulVec_mulVec]
  rintro _ ⟨v,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨-(X *ᵥ v),rfl⟩,?_⟩
  rw [map_neg,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,add_mulVec,
    Matrix.mulVec_mulVec,add_neg_cancel_right]

theorem first_tail (hw : AlgebraicIndependent K w) (i : Fin 4) :
    (first x w i).mulVecLin.range ⊔ (tail x w i).mulVecLin.range =
      (U w * P x i).mulVecLin.range ⊔ (Z w).mulVecLin.range := by
  have s : (S w i).mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective
      (Matrix.mulVec_injective_of_det_ne_zero (S_det hw i)))
  rw [tail,add_comm (first x w i * D w i),sup_comm,shear_range,sup_comm,Matrix.mulVecLin_mul (Z w),
    LinearMap.range_comp_of_range_eq_top _ s,first]
  split
  · rfl
  exact shear_range _ _ _

def planes (x : Raw N → L) (w : Aux n N → L) (i : Fin 4) : Space L n N :=
  if i.val < 2 then (first x w i).mulVecLin.range
  else (first x w i).mulVecLin.range ⊔ (tail x w i).mulVecLin.range

theorem geometry {F : Fin 4 → Frame L (Fin (N+N))}
    (hx : AlgebraicIndependent K x) (hw : AlgebraicIndependent K w) (hj : j ≤ N)
    (hmid : ∀ i, flag (F i) N = (P x i).mulVecLin.range) :
    Position (planes x w) ∧ residual (planes x w) = (Z w).mulVecLin.range ∧
      large (planes x w) = (U w).mulVecLin.range ∧
      ∀ T : Space L n N, Outside (planes x w) j T ↔
        ∃ Q : ↥(solutions F (Four.parts N j) (Four.width N j)), Q.val.map (U w).mulVecLin = T := by
  apply outer_geometry hj _ _ (inj_U hw) (disjoint_UZ hw)
  · intro i
    rw [planes,first_tail hw,hmid,← LinearMap.range_comp,← Matrix.mulVecLin_mul]
    split
    next h => rw [first,ite_eq_left h]
    rfl
  · rw [hmid,hmid]
    exact pair_disjoint hx (by decide)
  rw [hmid,hmid]
  exact pair_disjoint hx (by decide)

end ThreePlane.Exchange.Realize.Spread
