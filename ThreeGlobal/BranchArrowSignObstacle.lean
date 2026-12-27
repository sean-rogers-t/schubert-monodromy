module

public import ThreeGlobal.BranchArrowSignSpan
import Schubert.PenSimpleGeneric

/-!
# A nonzero quadratic obstruction

The difference of the two projections is a tangent at the mixed point.
Vary the ambient arrows by maps into the first packet killing the second.
On the mixed incidence this varies only the extension blocks. If the
quadratic obstruction were attainable, differentiating that condition
would make every motion attainable by the preceding span theorem.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar a : ι → Arrows n L} {H P : Packet ι n L} {C F : Changes ι n L}

variable [CharZero K] [Fintype ι]

theorem Balanced.constant (h : Balanced ar H) (free : AlgebraicIndependent K (entries ar))
    (D : Derivation K L L)
    (hd : ∀ b, (matrixOf ar b).map D ∈ stable (H (armSource b)) (H (armTarget b))) :
    ∀ v x, x ∈ H v → D ∘ x ∈ H v := by
  choose X hx using fun v => one_velocity D (H v)
  have hz := h.rigid free X (by
    intro v x e
    change x = 0 at e
    rw [e, Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top) (by
      intro b
      have u := Submodule.sub_mem _ (hd b) (arrow_velocity (hx _) (hx _) (h.keep b))
      rwa [sub_sub_cancel] at u)
  intro v x hv
  simpa only [sub_add_cancel] using (H v).add_mem (hx v x hv) (hz v x hv)

namespace Twin

variable (h : Twin ar a H P C F)
include h

theorem constant (free : AlgebraicIndependent K (entries ar))
    (eh : Balanced ar H) (ep : Balanced ar P) (D : Derivation K L L)
    (hk : ∀ v x, C v *ᵥ x = 0 → C v *ᵥ (D ∘ x) = 0)
    (dh : ∀ b, (matrixOf ar b).map D ∈ stable (H (armSource b)) (H (armTarget b)))
    (dp : ∀ b, (matrixOf ar b).map D ∈ stable (P (armSource b)) (P (armTarget b))) :
    (∀ v x, D ∘ (C v *ᵥ x) = C v *ᵥ (D ∘ x)) ∧
    (∀ v x, D ∘ (F v *ᵥ x) = F v *ᵥ (D ∘ x)) := by
  constructor
  · intro v x
    have t := hk v (C v *ᵥ x - x) (by rw [Matrix.mulVec_sub, h.fc _ _ (h.lc v x), sub_self])
    rw [show D ∘ (C v *ᵥ x - x) = D ∘ (C v *ᵥ x) - D ∘ x from
      funext fun _ => map_sub D _ _, Matrix.mulVec_sub,
      h.fc _ _ (Balanced.constant eh free D dh _ _ (h.lc v x))] at t
    exact sub_eq_zero.mp t
  intro v x
  have t := hk v (F v *ᵥ x - x) (by rw [Matrix.mulVec_sub, h.cf, sub_self])
  have u := congrArg (F v *ᵥ ·) t
  rw [h.fC, Matrix.mulVec_zero, show D ∘ (F v *ᵥ x - x) = D ∘ (F v *ᵥ x) - D ∘ x from
    funext fun _ => map_sub D _ _, Matrix.mulVec_sub,
    h.ff _ _ (Balanced.constant ep free D dp _ _ (h.lf v x))] at u
  exact sub_eq_zero.mp u

theorem obstruction (free : AlgebraicIndependent K (entries ar))
    (eh : Balanced ar H) (ep : Balanced ar P)
    (hk : ∀ (D : Derivation K L L) v x, C v *ᵥ x = 0 → C v *ᵥ (D ∘ x) = 0)
    (same : ∀ b x, C (armSource b) *ᵥ x = 0 → matrixOf a b *ᵥ x = matrixOf ar b *ᵥ x)
    (crit : attained a H ≠ ⊤) :
    (fun b => (F-C) (armTarget b) * deltaAt a (F-C) b) ∉ attained a H := by
  intro ho
  apply crit
  apply h.span free eh ep
  intro Z
  let U : Motions ι n L := fun b => C (armTarget b) * Z b * (1 - F (armSource b))
  let : Fintype (Entry ι n) := Fintype.ofFinite _
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe free (fun i => U i.1 i.2.1 i.2.2)
  have dM (b) : (matrixOf ar b).map D = U b := Matrix.ext fun i j => hD ⟨b,i,j⟩
  have dh (b) : (matrixOf ar b).map D ∈ stable (H (armSource b)) (H (armTarget b)) := by
    intro x _
    rw [dM, show U b = _ from rfl, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h.lc _ _
  have dp (b) (x) (hx : x ∈ P (armSource b)) : (matrixOf ar b).map D *ᵥ x = 0 := by
    rw [dM, show U b = _ from rfl, ← mulVec_mulVec, Matrix.sub_mulVec,
      one_mulVec, h.ff _ _ hx, sub_self, Matrix.mulVec_zero]
  have const := Balanced.constant eh free D dh
  obtain ⟨dc, df⟩ := h.constant free eh ep D (hk D) dh (by
    intro b x hx
    rw [dp b x hx]
    exact Submodule.zero_mem _)
  let G := F-C
  have dg (v) (x) : D ∘ (G v *ᵥ x) = G v *ᵥ (D ∘ x) := by
    rw [show G v = F v-C v from rfl, Matrix.sub_mulVec, Matrix.sub_mulVec,
      show D ∘ (F v *ᵥ x - C v *ᵥ x) = D ∘ (F v *ᵥ x) - D ∘ (C v *ᵥ x) from
      funext fun _ => map_sub D _ _, dc, df]
  have kg (v) (x) : C v *ᵥ (G v *ᵥ x) = 0 := by
    rw [show G v = F v-C v from rfl, Matrix.sub_mulVec, Matrix.mulVec_sub,
      h.cf, h.fc _ _ (h.lc _ _), sub_self]
  have fg (v) (x) : F v *ᵥ (G v *ᵥ x) = 0 := by rw [← h.fC, kg, Matrix.mulVec_zero]
  have da (b) (x) (hx : x ∈ H (armSource b)) : (matrixOf a b).map D *ᵥ x = 0 := by
    have d := congrArg (fun y => D ∘ y) (h.identify b x hx)
    rw [df, derivative_mulVec, Matrix.mulVec_add, h.identify b _ (const _ _ hx),
      derivative_mulVec D (matrixOf ar b), df, dp _ _ (h.lf _ _), add_zero,
      add_eq_left] at d
    have mem := (H (armTarget b)).sub_mem (const _ _ (h.mixed b _ hx))
      (h.mixed b _ (const _ _ hx))
    rw [derivative_mulVec, add_sub_cancel_left] at mem
    have c := congrArg (C (armTarget b) *ᵥ ·) d
    rwa [h.cf, h.fc _ _ mem, Matrix.mulVec_zero] at c
  have dn (b) (x) :
      G (armTarget b) *ᵥ ((matrixOf a b).map D *ᵥ (G (armSource b) *ᵥ x)) =
      G (armTarget b) *ᵥ (Z b *ᵥ (G (armSource b) *ᵥ x)) := by
    have d := congrArg (fun y => D ∘ y) (same b _ (kg (armSource b) x))
    rw [derivative_mulVec, derivative_mulVec D (matrixOf ar b), same b _ (hk D _ _ (kg _ _)),
      add_right_inj, dM, show U b = _ from rfl, ← mulVec_mulVec, ← mulVec_mulVec,
      Matrix.sub_mulVec, one_mulVec, fg, sub_zero] at d
    rw [d, show G (armTarget b) = F _ - C _ from rfl, Matrix.sub_mulVec, Matrix.sub_mulVec,
      h.fC, h.fc _ _ (h.lc _ _)]
  have du (b) (x) : (matrixOf a b).map D *ᵥ x ∈ H (armTarget b) := by
    have t := (H (armTarget b)).sub_mem (const _ _ (h.ambient b x)) (h.ambient b (D ∘ x))
    rw [show D ∘ (matrixOf a b *ᵥ x - matrixOf ar b *ᵥ x) =
      D ∘ (matrixOf a b *ᵥ x) - D ∘ (matrixOf ar b *ᵥ x) from funext fun _ => map_sub D _ _,
      derivative_mulVec, derivative_mulVec D (matrixOf ar b), dM,
      show U b *ᵥ x = _ from (mulVec_mulVec _ _ _).symm,
      ← mulVec_mulVec] at t
    convert (H (armTarget b)).add_mem t (h.lc (armTarget b) (Z b *ᵥ ((1-F (armSource b)) *ᵥ x)))
      using 1
    abel
  change (fun b => G (armTarget b) * deltaAt a G b) ∈ _ at ho
  obtain ⟨Y,hy⟩ := (mem_attained _).mp ho
  refine (mem_attained _).mpr ⟨fun v => -(Y v).map D, ?_⟩
  intro b x hx
  have t := (H (armTarget b)).sub_mem (const _ _ (hy b x hx)) (hy b _ (const _ _ hx))
  have dd {i : ℕ} (x y : Fin i → L) : D ∘ (x-y) = D ∘ x - D ∘ y :=
    funext fun _ => map_sub D _ _
  simp only [deltaAt, ← mulVec_mulVec, Matrix.sub_mulVec,
    dd, dg, derivative_mulVec D (matrixOf a b), derivative_mulVec D (Y _),
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_zero, da b _ hx, dn] at t
  change (G (armTarget b) * Z b * G (armSource b) - _) *ᵥ x ∈ _
  simp only [deltaAt, ← mulVec_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.mulVec_neg]
  convert (H (armTarget b)).sub_mem (du b (Y (armSource b) *ᵥ x)) t using 1
  abel

end Twin

end Branch

end ThreePlane.Exchange
