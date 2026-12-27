module

public import ThreePlane.FullFlags

/-!
# Annihilators for the antidiagonal pairing

Reversing the coordinates identifies the dual space with the original
space and makes the standard flag self-dual. All dimension statements
hold over an arbitrary field, including in characteristic two.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open Module

variable {L : Type*} [Field L] {n : ℕ}

/-- The vector `y` represents the functional with coefficients `y j.rev`. -/
def pairing : (Fin n → L) ≃ₗ[L] Dual L (Fin n → L) :=
  (LinearEquiv.funCongrLeft L L Fin.revPerm).trans (Pi.basisFun L (Fin n)).toDualEquiv

theorem pairing_apply (y x : Fin n → L) :
    pairing y x = ∑ j, x j * y j.rev := by
  let b := Pi.basisFun L (Fin n)
  conv_lhs => rw [← b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  change b.repr x j * b.toDual (fun i => y i.rev) (b j) = _
  rw [Basis.toDual_apply_left, Pi.basisFun_repr, Pi.basisFun_repr]

theorem pairing_comm (x y : Fin n → L) :
    (∑ j, x j * y j.rev) = ∑ j, y j * x j.rev :=
  Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [mul_comm]

/-- The orthogonal complement with respect to the antidiagonal pairing. -/
def ann (H : Submodule L (Fin n → L)) : Submodule L (Fin n → L) :=
  H.dualAnnihilator.comap pairing.toLinearMap

theorem mem_ann {H : Submodule L (Fin n → L)} {y : Fin n → L} :
    y ∈ ann H ↔ ∀ x ∈ H, (∑ j, x j * y j.rev) = 0 := by
  change pairing y ∈ H.dualAnnihilator ↔ _
  simp only [Submodule.mem_dualAnnihilator, pairing_apply]

theorem finrank_ann_add (H : Submodule L (Fin n → L)) :
    finrank L (ann H) + finrank L H = n := by
  unfold ann
  rw [(pairing.ofSubmodule' H.dualAnnihilator).finrank_eq, add_comm,
    Subspace.finrank_add_finrank_dualAnnihilator_eq]
  simp

theorem finrank_ann (H : Submodule L (Fin n → L)) :
    finrank L (ann H) = n - finrank L H := by
  have := finrank_ann_add H
  omega

theorem ann_ann (H : Submodule L (Fin n → L)) : ann (ann H) = H := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro x hx
    exact mem_ann.mpr fun y hy => (pairing_comm y x).trans (mem_ann.mp hy x hx)
  · have h := finrank_ann_add H
    have h' := finrank_ann_add (ann H)
    omega

theorem ann_sup (H U : Submodule L (Fin n → L)) :
    ann (H ⊔ U) = ann H ⊓ ann U := by
  rw [ann, Submodule.dualAnnihilator_sup_eq, Submodule.comap_inf]
  rfl

theorem finrank_ann_inf_ann (H U : Submodule L (Fin n → L)) :
    finrank L ↥(ann H ⊓ ann U) + finrank L H + finrank L U =
      n + finrank L ↥(H ⊓ U) := by
  rw [← ann_sup, add_assoc, ← Submodule.finrank_sup_add_finrank_inf_eq,
    ← add_assoc, finrank_ann_add]

/-- In two frames dual in reverse order, complementary flag steps are
annihilators of one another. -/
theorem flag_eq_ann {g h : Frame L (Fin n)}
    (hgh : ∀ j l : Fin n, (∑ r, g j r * h l r.rev) = if j = l.rev then 1 else 0)
    {t : ℕ} (ht : t ≤ n) :
    Frame.flag h (n - t) = ann (Frame.flag g t) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    have hv : Frame.flag g t ≤ LinearMap.ker (pairing (h l)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change pairing (h l) (g j) = 0
      rw [pairing_apply, hgh, ite_eq_right]
      change l.val < n - t at hl
      change j.val < t at hj
      rintro rfl
      rw [Fin.val_rev] at hj
      omega
    exact mem_ann.mpr fun x hx => (pairing_apply _ x).symm.trans (hv hx)
  · rw [Frame.flag_dim, finrank_ann, Frame.flag_dim]
    omega

end ThreePlane.Duality
