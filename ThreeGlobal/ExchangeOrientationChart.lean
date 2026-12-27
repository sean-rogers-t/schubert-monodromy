module

public import ThreeGlobal.ExchangeOrientationField

/-!
# Irreducibility over the field of a marked cut

Coordinates on the pointed block are rational in the block entries
and its marked subspace. The regular orientation therefore rules out
new algebraic scalars in the field of every such coordinate tuple.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Cover
open Block Branch PacketChart

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d : ArmVertex ι n → ℕ} {r : VectorZ ι n} {M : Family d L} {A : Subspaces d L}
    (a : Block.Chart K d r) {x : a.Slot → L}

theorem Block.Chart.fixed_slots
    (hm : a.outer x = M) (ha : ∀ v, (a.gauge v).plane (a.gr x v) = A v)
    (σ : L ≃ₐ[K] L) (fix : ∀ i, σ (values M i) = values M i)
    (cut : ∀ v, conjugatePlane σ (A v) = A v) :
    ∀ i, σ (x i) = x i := by
  have graph (v) : (a.gr x v).map σ.toAlgHom = a.gr x v := by
    apply (a.gauge v).plane_injective L
    rw [Gauge.plane_map,ha]
    exact (conjugatePlane_eq_fieldImage σ _).symm.trans (cut v)
  have frame (b) : (a.framed x b).map σ.toAlgHom = a.framed x b := by
    rw [Block.Chart.framed,hm,← Gauge.arrow_map]
    rw [show (M b).map σ.toAlgHom = M b from Matrix.ext fun i j => fix ⟨b,i,j⟩]
  have parts (b) : (a.parts x b).map σ.toAlgHom.toRingHom = a.parts x b := by
    rw [← a.extract x b]
    let P := a.framed x b
    have h₁₁ : P.toBlocks₁₁.map σ.toAlgHom = P.toBlocks₁₁ := congrArg Matrix.toBlocks₁₁ (frame b)
    have h₁₂ : P.toBlocks₁₂.map σ.toAlgHom = P.toBlocks₁₂ := congrArg Matrix.toBlocks₁₂ (frame b)
    have h₂₂ : P.toBlocks₂₂.map σ.toAlgHom = P.toBlocks₂₂ := congrArg Matrix.toBlocks₂₂ (frame b)
    apply Blocks.ext
    · exact h₁₂
    · change (P.toBlocks₁₁ + P.toBlocks₁₂ * a.gr x (armSource b)).map σ.toAlgHom = _
      rw [Matrix.map_add _ (map_add _),Matrix.map_mul,h₁₁,h₁₂,graph]
      rfl
    · change (P.toBlocks₂₂ - a.gr x (armTarget b) * P.toBlocks₁₂).map σ.toAlgHom = _
      rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,h₂₂,h₁₂,graph]
      rfl
  rintro (⟨v,i,j⟩ | ⟨b,⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩)
  · exact congrArg (fun C => C i j) (graph v)
  · exact congrArg (fun C => C.U i j) (parts b)
  · exact congrArg (fun C => C.W i j) (parts b)
  exact congrArg (fun C => C.B i j) (parts b)

theorem Block.Chart.coordField_le (hm : a.outer x = M) :
    coordField K (values M) ≤ coordField K x :=
  coordField_poly ((a.eval_outer x).trans (congrArg values hm))

variable [CharZero K] [IsAlgClosed L]

theorem CutRegular.chart_scalar (s : CutRegular K M A)
    (hm : a.outer x = M) (ha : ∀ v, (a.gauge v).plane (a.gr x v) = A v)
    {z : L} (hz : z ∈ coordField K x)
    (alg : IsAlgebraic (coordField K (values M)) z) : z ∈ coordField K (values M) := by
  refine s.descend alg ?_
  intro σ fix cut
  let F := coordField K x
  have eq : σ.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    exact a.fixed_slots hm ha σ fix cut i
  exact DFunLike.congr_fun eq ⟨z,hz⟩

/-- Marking this cut preserves every irreducible multivariate
polynomial over the block field. -/
theorem CutRegular.chart_irreducible (s : CutRegular K M A)
    (hm : a.outer x = M) (ha : ∀ v, (a.gauge v).plane (a.gr x v) = A v)
    {T : Type} {p : MvPolynomial T (coordField K (values M))} (hp : Irreducible p) :
    Irreducible (MvPolynomial.map (IntermediateField.inclusion (a.coordField_le hm)).toRingHom p) :=
  CutField.irreducible _ (fun _ hz => s.chart_scalar a hm ha hz) hp


end ThreePlane.Exchange
