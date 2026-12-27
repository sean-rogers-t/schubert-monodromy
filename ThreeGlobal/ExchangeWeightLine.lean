module

public import ThreeGlobal.ExchangeWeightDeriv
public import ThreeGlobal.ExchangeWeightPrime
public import ThreeGlobal.ExchangeObserveWeight

/-!
# Nonvanishing on a line of extension variations

Start with a free marked chart. Choose a matrix with entries in the
constant field and project it to the pure extension block. At any point
on this line a second derivation can correct the motion of the projector
without changing it again. This leaves only the line direction as a
possible missing velocity.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Matrix ThreePlane.Pair ThreePlane.Profile Block CutField Branch.Incidence

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ}
    {e : J ≃ Block.Index d ⊕ T} {p : MvPolynomial J K}
    {M W Y : Family d L} {I : Subspaces d L} {U : VertexMaps d d L}

private theorem rate_keeps (proj : Projection ⊥ I U)
    (hw : Window I I W) (D : Derivation K L L) :
    keeps (fun b => (W b).map D) I := by
  intro b x hx
  have kill : W b * U (armSource b) = 0 := by
    apply Matrix.mulVec_injective
    funext z
    rw [← mulVec_mulVec,Matrix.zero_mulVec]
    exact hw.1 b _ (proj.land _ z)
  have eq := congrArg (fun B => Matrix.map B D) kill
  rw [diff_product,Matrix.map_zero _ (map_zero D)] at eq
  have k := congrArg (fun B => B *ᵥ x) eq
  rw [Matrix.add_mulVec,Matrix.zero_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    proj.on_image _ _ hx] at k
  rw [eq_neg_of_add_eq_zero_right k]
  exact (I _).neg_mem (hw.2 b _)

private theorem rate_zero (D : Derivation K L L)
    (frozen : ∀ v, (U v).map D = 0)
    (constant : ∀ i, values Y i ∈ Set.range (algebraMap K L))
    (b : ArmArrow ι n) : (Projection.first U Y b).map D = 0 := by
  have h : (Y b).map D = 0 := by
    ext i j
    obtain ⟨k,hk⟩ := constant ⟨b,i,j⟩
    change algebraMap K L k = Y b i j at hk
    rw [Matrix.map_apply,← hk,D.map_algebraMap,Matrix.zero_apply]
  have o : (1 : Matrix (Fin (d (armSource b))) (Fin (d (armSource b))) L).map D = 0 := by
    ext i j
    simp [Matrix.one_apply,apply_ite D]
  simp only [Projection.first,diff_product,Matrix.map_sub _ (map_sub D),o,h,frozen,
    sub_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]

variable [Fintype ι] [CharZero K]

theorem plug_ne_zero_extension (hp : Prime p) (mix : ∃ j, e.symm (.inr j) ∈ p.vars)
    (hi : AlgebraicIndependent K (values M)) (proj : Projection ⊥ I U)
    (free : ∀ V : Family d L, keeps V I →
        ∃ D : Derivation K L L, (∀ b, (M b).map D = V b) ∧ ∀ v, (U v).map D = 0)
    (constant : ∀ i, values Y i ∈ Set.range (algebraMap K L)) (c : L) :
    plug K e (values (M+c • Projection.first U Y)) p ≠ 0 := by
  classical
  let W := Projection.first U Y
  apply plug_ne_zero_of_derivatives e hp mix (w := values W)
  intro v
  obtain ⟨D,hD⟩ := Four.Data.independent_iff.mp hi v
  let V : Family d L := fun b => (-c) • (W b).map D
  have hk : keeps V I := by
    intro b x hx
    rw [show V b = _ from rfl,Matrix.smul_mulVec]
    exact (I _).smul_mem _ (rate_keeps proj (proj.first_window (keeps_bot Y)) D b x hx)
  obtain ⟨D',hv,hu⟩ := free V hk
  refine ⟨D+D',-(D c + D' c),fun i => ?_⟩
  have hm : D' (values M i) = (-c) * D (values W i) :=
    congrArg (fun B => B i.2.1 i.2.2) (hv i.1)
  have hw : D' (values W i) = 0 :=
    congrArg (fun B => B i.2.1 i.2.2) (rate_zero D' hu constant i.1)
  change D (values M i + c * values W i) + D' (values M i + c * values W i) +
    -(D c + D' c) * values W i = v i
  rw [map_add,map_add,D.leibniz,D'.leibniz,hD,hm,hw]
  simp only [smul_eq_mul]
  ring

end ThreePlane.Exchange.Obstruction
