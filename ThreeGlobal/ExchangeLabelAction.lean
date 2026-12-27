module

public import ThreeGlobal.ExchangeLabel
public import ThreeGlobal.ExchangeAction

/-!
# Galois action on labels

Conjugating matrices commutes with the differential when the arrow
entries are fixed. Thus the action by precomposition on test pairs
agrees with transport of every subquotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {A B C D : Packet ι n L}

section Matrices

variable {a b : ℕ} {U : Submodule L (Fin a → L)} {V : Submodule L (Fin b → L)}
    {M : Matrix (Fin b) (Fin a) L}

private theorem stable_conjugate (σ : L ≃ₐ[K] L) (h : M ∈ stable U V) :
    M.map σ ∈ stable (conjugatePlane σ U) (conjugatePlane σ V) := by
  rw [conjugatePlane_eq_fieldImage,conjugatePlane_eq_fieldImage]
  exact Carries.extend h σ.toAlgHom.toRingHom

theorem stable_conjugate_iff (σ : L ≃ₐ[K] L) :
    M.map σ ∈ stable (conjugatePlane σ U) (conjugatePlane σ V) ↔ M ∈ stable U V := by
  refine ⟨?_,stable_conjugate σ⟩
  intro h
  have he := stable_conjugate σ⁻¹ h
  rwa [← conjugatePlane_mul,← conjugatePlane_mul,inv_mul_cancel,conjugatePlane_one,
    conjugatePlane_one,show (M.map σ).map (σ⁻¹ : L ≃ₐ[K] L) = M from Matrix.ext fun _ _ =>
      σ.symm_apply_apply _] at he

end Matrices

theorem deltaAt_move (g : fixing K ar) (X : Changes ι n L) (b : ArmArrow ι n) :
    deltaAt ar (fun v => (X v).map g.val) b = (deltaAt ar X b).map g.val := by
  have h : (matrixOf ar b).map g.val = matrixOf ar b :=
    Matrix.ext fun i j => g.property ⟨b,i,j⟩
  simp only [deltaAt,Matrix.map_sub _ (map_sub g.val),Matrix.map_mul,h]

private theorem homZero_back (g : fixing K ar)
    (h : HomZero ar (move g A) (move g B) (move g C) (move g D)) :
    HomZero ar A B C D := by
  intro X hx hy hd v
  have hδ (b : ArmArrow ι n) : deltaAt ar (fun w => (X w).map g.val) b ∈
      stable ((move g B) (armSource b)) ((move g C) (armTarget b)) := by
    rw [deltaAt_move]
    exact stable_conjugate g.val (hd b)
  exact (stable_conjugate_iff g.val).mp (h _ (fun w => stable_conjugate g.val (hx w))
    (fun w => stable_conjugate g.val (hy w)) hδ v)

/-- Transport all four packets in a Hom test simultaneously. -/
theorem homZero_move (g : fixing K ar) (A B C D : Packet ι n L) :
    HomZero ar (move g A) (move g B) (move g C) (move g D) ↔ HomZero ar A B C D := by
  refine ⟨homZero_back g,fun h => homZero_back g⁻¹ ?_⟩
  simpa only [move_back] using h

def translateLabel (g : fixing K ar) (t : Label ar) : Label ar where
  incoming A B := t.incoming (move g⁻¹ A) (move g⁻¹ B)
  outgoing A B := t.outgoing (move g⁻¹ A) (move g⁻¹ B)

theorem translateLabel_one (t : Label ar) :
    translateLabel (1 : fixing K ar) t = t := by
  simp only [translateLabel,inv_one,move_one]

theorem translateLabel_mul (g h : fixing K ar) (t : Label ar) :
    translateLabel (g*h) t = translateLabel g (translateLabel h t) := by
  simp only [translateLabel,_root_.mul_inv_rev,move_mul]

/-- Act on both test tables by moving their arguments back. -/
def labelAction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L) :
    fixing K ar →* Equiv.Perm (Label ar) where
  toFun g :=
    { toFun := translateLabel g
      invFun := translateLabel g⁻¹
      left_inv t := by rw [← translateLabel_mul,inv_mul_cancel,translateLabel_one]
      right_inv t := by rw [← translateLabel_mul,mul_inv_cancel,translateLabel_one] }
  map_one' := Equiv.Perm.ext fun t => translateLabel_one t
  map_mul' g h := Equiv.Perm.ext fun t => translateLabel_mul g h t

theorem label_move (g : fixing K ar) (A B : Packet ι n L) :
    label ar (move g A) (move g B) = labelAction K ar g (label ar A B) := by
  apply Label.ext
  · funext C D
    change HomZero ar C D (move g A) (move g B) =
      HomZero ar (move g⁻¹ C) (move g⁻¹ D) A B
    rw [← homZero_move g (move g⁻¹ C) (move g⁻¹ D) A B,back_move,back_move]
  funext C D
  change HomZero ar (move g A) (move g B) C D =
    HomZero ar A B (move g⁻¹ C) (move g⁻¹ D)
  rw [← homZero_move g A B (move g⁻¹ C) (move g⁻¹ D),back_move,back_move]

theorem label_congr (g : fixing K ar) (h : label ar A B = label ar C D) :
    label ar (move g A) (move g B) = label ar (move g C) (move g D) := by
  rw [label_move,label_move,h]

end ThreePlane.Exchange
