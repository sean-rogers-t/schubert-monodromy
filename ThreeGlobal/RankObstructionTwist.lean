module

public import ThreeGlobal.RankObstructionPiece
public import ThreeGlobal.RankObstructionTransfer

/-!
# Transport of cuts and marks under field automorphisms
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

open ThreePlane.Frame
variable {K : Type} [Field K] [Algebra K L]

def shift (σ : L ≃ₐ[K] L) (A : Subspaces a L) : Subspaces a L :=
  fun v => conjugatePlane σ (A v)

theorem shift_mono (σ : L ≃ₐ[K] L) : Monotone (shift (a := a) σ) := by
  intro A B l v x hx
  exact (mem_conjugatePlane _ _ _).mpr (l v ((mem_conjugatePlane _ _ _).mp hx))

theorem shift_back (σ : L ≃ₐ[K] L) (A : Subspaces a L) : shift σ.symm (shift σ A) = A := by
  funext v
  rw [shift,shift,← conjugatePlane_mul,show σ.symm * σ = 1 from inv_mul_cancel _,conjugatePlane_one]

theorem ranks_shift (σ : L ≃ₐ[K] L) (A : Subspaces a L) : ranks (shift σ A) = ranks A :=
  funext fun v => congrArg Nat.cast (conjugatePlane_finrank σ (A v))

theorem back_vec {m k : ℕ} (σ : L ≃ₐ[K] L) (Z : Matrix (Fin m) (Fin k) L) (x : Fin k → L) :
    σ.symm ∘ (Z.map σ *ᵥ x) = Z *ᵥ (σ.symm ∘ x) := by
  have eq : (Z.map σ).map σ.symm = Z := by
    ext r s
    exact σ.symm_apply_apply _
  exact (funext (σ.symm.toRingHom.map_mulVec (Z.map σ) x)).trans
    (congrArg (fun A => A *ᵥ σ.symm ∘ x) eq)

theorem shift_keeps (σ : L ≃ₐ[K] L) (h : keeps M A) : keeps (twist σ M) (shift σ A) := by
  intro e x hx
  apply (mem_conjugatePlane _ _ _).mpr
  change σ.symm ∘ ((M e).map σ *ᵥ x) ∈ _
  rw [back_vec]
  exact h e _ ((mem_conjugatePlane _ _ _).mp hx)

theorem back_keeps (σ : L ≃ₐ[K] L) (h : keeps (twist σ M) A) : keeps M (shift σ.symm A) := by
  have t := shift_keeps σ.symm h
  rwa [untwist] at t

theorem Cut.shifted (h : Cut w M A) (σ : L ≃ₐ[K] L) : Cut w (twist σ M) (shift σ A) :=
  ⟨shift_keeps σ h.keep,by rw [ranks_shift,h.zero]⟩

theorem Semistable.twisted (h : Semistable w M) (σ : L ≃ₐ[K] L) : Semistable w (twist σ M) := by
  refine ⟨fun V hv => ?_,h.zero⟩
  rw [← ranks_shift σ.symm V]
  exact h.nonneg _ (back_keeps σ hv)

theorem Quiet.shifted (h : Quiet w D M A B) (l : A ≤ B) (σ : L ≃ₐ[K] L) :
    Quiet w D (twist σ M) (shift σ A) (shift σ B) := by
  let e : Correspondence w M (twist σ M) A B (shift σ A) (shift σ B) :=
    { f := shift σ
      g := shift σ.symm
      fm := shift_mono _
      gm := shift_mono _
      left U _ _ := shift_back σ U
      right V _ _ := shift_back σ.symm V
      low := rfl
      high := rfl
      fromA _ _ _ u := u.shifted σ
      fromC _ _ _ v := ⟨back_keeps σ v.keep,by rw [ranks_shift,v.zero]⟩
      dim _ _ _ _ _ := by rw [ranks_shift,ranks_shift] }
  exact e.forward l h

theorem MapMod.twisted {X : VertexMaps a b L} (h : MapMod M N ⊤ C X)
    (σ : L ≃ₐ[K] L) : MapMod (twist σ M) (twist σ N) ⊤ (shift σ C) (twistMap σ X) := by
  intro e x _
  apply (mem_conjugatePlane _ _ _).mpr
  change σ.symm ∘ (_ - _ : Fin _ → L) ∈ C _
  rw [show ∀ u v : Fin _ → L, σ.symm ∘ (u - v) = σ.symm ∘ u - σ.symm ∘ v from
    fun u v => funext fun i => map_sub σ.symm (u i) (v i)]
  simp only [twist,twistMap,back_vec]
  exact h e _ Submodule.mem_top

end ThreePlane.Exchange.Obstruction
