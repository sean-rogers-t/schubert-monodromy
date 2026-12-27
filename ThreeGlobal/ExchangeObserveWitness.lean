module

public import ThreeGlobal.ExchangeObserveDescent

/-!
# Perturbations preserving all conjugate rank witnesses
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open MvPolynomial ThreePlane.Cover Branch

variable {b : ArmVertex ι n → ℕ} {r : VectorZ ι n}
  {H : Family a L} {D : Family b L} {Q : VertexMaps a b L}

theorem Intertwines.kernel_rank (h : Intertwines H D Q)
    (hq : ∀ v, ((Q v).rank : ℤ) = r v) :
    keeps H (fun v => (Q v).mulVecLin.ker) ∧
      ranks (fun v => (Q v).mulVecLin.ker) = asInt a - r := by
  constructor
  · intro b x hx
    change Q (armSource b) *ᵥ x = 0 at hx
    change Q (armTarget b) *ᵥ (H b *ᵥ x) = 0
    rw [mulVec_mulVec,h b,← mulVec_mulVec,hx,mulVec_zero]
  funext v
  have e := (Q v).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at e
  rw [Block.ranks,Pi.sub_apply,asInt,← hq]
  omega

theorem Intertwines.image_rank (h : Intertwines H D Q)
    (hq : ∀ v, ((Q v).rank : ℤ) = r v) :
    keeps D (fun v => (Q v).mulVecLin.range) ∧
      ranks (fun v => (Q v).mulVecLin.range) = r := by
  constructor
  · rintro b _ ⟨x,rfl⟩
    refine ⟨H b *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h b,← mulVec_mulVec]
  funext v
  rw [Block.ranks,Matrix.finrank_range_mulVecLin,hq]

theorem twistMap_rank (τ : L ≃ₐ[K] L) (hq : ∀ v, ((Q v).rank : ℤ) = r v) :
    ∀ v, ((twistMap τ Q v).rank : ℤ) = r v := by
  intro v
  rw [← hq]
  exact congrArg Nat.cast (Incidence.rank_map τ.toAlgHom (Q v))

variable [CharZero K] [IsAlgClosed L]
  {P : MvPolynomial (Block.Index a ⊕ Block.Index b) K}

theorem MixedAt.kernel_minors {A : Subspaces a L} {W : Family a L}
    (m : MixedAt (Equiv.refl _) P H (values D))
    (p : P ∈ incidenceIdeal K a b r) (free : AlgebraicIndependent K (values H))
    (u : Intertwines H D Q) (rank : ∀ v, ((Q v).rank : ℤ) = r v)
    (all : ∀ T, keeps H T → ranks T = asInt a - r → A ≤ T) (w : Window ⊥ A W) :
    Minors (plug K (Equiv.refl _) (values H) P)
      (plug K (Equiv.refl _) (values (H+W)) P) := by
  apply m.compare free
  intro τ h
  have v := u.twisted τ
  rw [h] at v
  have rk := twistMap_rank τ rank
  obtain ⟨k,s⟩ := v.kernel_rank rk
  have le := all _ k s
  have comm : Intertwines (H+W) (twist τ D) (twistMap τ Q) := by
    intro b
    have zero : twistMap τ Q (armTarget b) * W b = 0 := by
      apply Matrix.mulVec_injective
      funext t
      rw [← mulVec_mulVec,Matrix.zero_mulVec]
      exact le _ (w.2 b t)
    rw [Pi.add_apply,Matrix.mul_add,zero,add_zero,v b]
  rw [eval_plug]
  exact Incidence.le_pair K comm rk p

theorem MixedAt.image_minors {A : Subspaces b L} {W : Family b L}
    (m : MixedAt (Equiv.sumComm _ _) P D (values H))
    (p : P ∈ incidenceIdeal K a b r) (free : AlgebraicIndependent K (values D))
    (u : Intertwines H D Q) (rank : ∀ v, ((Q v).rank : ℤ) = r v)
    (all : ∀ T, keeps D T → ranks T = r → T ≤ A) (w : Window A ⊤ W) :
    Minors (plug K (Equiv.sumComm _ _) (values D) P)
      (plug K (Equiv.sumComm _ _) (values (D+W)) P) := by
  apply m.compare free
  intro τ h
  have v := u.twisted τ
  rw [h] at v
  have rk := twistMap_rank τ rank
  obtain ⟨k,s⟩ := v.image_rank rk
  have le := all _ k s
  have comm : Intertwines (twist τ H) (D+W) (twistMap τ Q) := by
    intro b
    have zero : W b * twistMap τ Q (armSource b) = 0 := by
      apply Matrix.mulVec_injective
      funext t
      rw [← mulVec_mulVec,Matrix.zero_mulVec]
      exact w.1 b _ (le _ ⟨t,rfl⟩)
    rw [Pi.add_apply,Matrix.add_mul,zero,add_zero,v b]
  rw [eval_plug]
  have eq : Sum.elim (values (D+W)) (τ ∘ values H) ∘ Equiv.sumComm _ _ =
      Sum.elim (values (twist τ H)) (values (D+W)) := by
    funext j
    cases j <;> rfl
  rw [eq]
  exact Incidence.le_pair K comm rk p

end ThreePlane.Exchange.Obstruction
