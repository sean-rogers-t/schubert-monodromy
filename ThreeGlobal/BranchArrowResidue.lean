module

public import ThreeGlobal.BranchArrowCritical
public import ThreeGlobal.BranchArrowInvolution

/-!
# Comparing a transposed pair with its specialization

The mixed parameter tuple satisfies exactly the equations of its
reduction. Transferring the graph comparison to a common overfield
then produces a nonzero infinitesimal motion at the reduced packet.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover MvPolynomial
open Cardinal Branch
open scoped TensorProduct

variable {K L E Ω R ι : Type} [Field K] [Field L] [Field E] [Field Ω] [CommRing R]
  [Algebra K L] [Algebra K E] [Algebra K Ω] [Algebra K R]
  {n : ℕ} {r : VectorZ ι n}

theorem Branch.common_overfield (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] :
    ∃ (T : Type) (_ : Field T) (_ : IsAlgClosed T) (_ : Algebra K T)
      (_ : L →ₐ[K] T) (_ : E →ₐ[K] T), ℵ₀ ≤ Algebra.trdeg K T := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (L ⊗[K] E)
  let := Ideal.Quotient.field P
  obtain ⟨T, _, _, _, _, _, big⟩ := Moving.exists_big K ((L ⊗[K] E) ⧸ P)
  let u := (IsScalarTower.toAlgHom K ((L ⊗[K] E) ⧸ P) T).comp (Ideal.Quotient.mkₐ K P)
  exact ⟨T, inferInstance, inferInstance, inferInstance, u.comp Algebra.TensorProduct.includeLeft,
    u.comp Algebra.TensorProduct.includeRight, big⟩

theorem Branch.entryIdeal_map {J : Type} (x : J → L) (f : L →ₐ[K] E) :
    entryIdeal K (f ∘ x) = entryIdeal K x := by
  ext p
  change aeval (R := K) (f ∘ x) p = 0 ↔ aeval (R := K) x p = 0
  exact (congrArg (· = 0) (comp_aeval_apply x f p).symm).to_iff.trans
    (map_eq_zero_iff f f.injective)

namespace PacketChart

variable (g : PacketChart K r) {ar : ι → Arrows n L} {a : ι → Arrows n Ω}

theorem mixed_critical (X Y : g.Graphs L) (hx : preserved ar (g.packet X))
    (hy : preserved ar (g.packet Y)) (hr : rk (g.packet X) = rk (g.packet Y))
    (ne : g.packet X ≠ g.packet Y)
    (U : g.Graphs Ω) (hu : preserved a (g.packet U))
    (f : L →ₐ[K] Ω) (he : f ∘ g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.parameters U a) :
    ¬HomZero a ⊥ (g.packet U) (g.packet U) ⊤ := by
  intro hz
  have hX (v) : (X v).map f = U v :=
    Matrix.ext fun i j => congrFun he (.inl ⟨v, i, j⟩)
  have hp (v) : (g.proj X v).map f = g.proj U v := by
    rw [proj, ← submatrix_map, Matrix.map_mul, Gauge.toChart_map, graphRows,
      fromCols_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_neg _ (map_neg _), hX]
    rfl
  have hW (b) : (g.quotient X ar b).map f = g.quotient U a b :=
    Matrix.ext fun i j => congrFun he (.inr ⟨b, .inr (.inl (g.outIndex _ i, g.outIndex _ j))⟩)
  have hU (b) : (g.restriction Y ar b).map f = g.restriction U a b :=
    Matrix.ext fun i j => congrFun he (.inr ⟨b, .inl (g.inIndex _ i, g.inIndex _ j)⟩)
  have hm := g.annihilate U hu hz (fun v => (g.inc Y v).map f) (by
    intro b
    have e : g.proj X (armTarget b) * g.inc Y (armTarget b) * g.restriction Y ar b =
        g.quotient X ar b * (g.proj X (armSource b) * g.inc Y (armSource b)) := by
      rw [Matrix.mul_assoc, ← g.restriction_commutes hy, ← Matrix.mul_assoc,
        g.quotient_commutes hx, Matrix.mul_assoc]
    have h := congrArg (fun M => Matrix.map M f) e
    simp only [Matrix.map_mul, hp, hW, hU] at h
    exact h)
  apply ne
  symm
  apply eq_of_rk_le _ hr.le
  intro v
  have em : g.proj X v * g.inc Y v = 0 := by
    apply Matrix.map_injective f.injective
    change (g.proj X v * g.inc Y v).map f = (0 : Matrix _ _ L).map f
    rw [Matrix.map_mul, hp, hm, Matrix.map_zero _ (map_zero _)]
  rw [← g.inc_range, ← g.proj_kernel]
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, em, Matrix.zero_mulVec]

theorem keep_of_recover (U : g.Graphs Ω)
    (e : g.recover (g.parameters U a) = entries a) : preserved a (g.packet U) := by
  intro b
  let i := g.gauge (armSource b)
  let j := g.gauge (armTarget b)
  let X := U (armSource b)
  let Y := U (armTarget b)
  let u := g.blocks U a b
  have he : i.unarrow j (glue X Y u) = matrixOf a b :=
    Matrix.ext fun s t => congrFun e ⟨b, s, t⟩
  rw [← he]
  apply (i.carries_iff j _ X Y).mpr
  rw [Gauge.arrow_unarrow, glue, graphCarries_blocks, sub_add_cancel, sub_add_cancel]

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed Ω] [IsDomain R]

theorem collision_critical (q : Problem K ar r)
    (X Y : g.Graphs L) (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (rx : rk (g.packet X) = r) (ry : rk (g.packet Y) = r)
    (ne : g.packet X ≠ g.packet Y)
    (U : g.Graphs Ω) (ht : (entryIdeal K (entries a)).height = 1)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] Ω) (i : L →ₐ[K] Ω)
    (V W : g.Slot → R)
    (hv : j ∘ V = g.parameters X ar) (hw : j ∘ W = g.parameters Y ar)
    (ev : ρ ∘ V = g.parameters U a) (ew : ρ ∘ W = g.parameters U a)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a) :
    preserved a (g.packet U) ∧ attained a (g.packet U) ≠ ⊤ ∧
      (entryIdeal K (g.parameters U a)).height ≤ 1 ∧
      entryIdeal K (g.mixedTuple (g.parameters X ar) (g.parameters Y ar)) =
        entryIdeal K (g.parameters U a) := by
  let t := g.parameters U a
  let c := g.mixedTuple V W
  have eq : aeval V ∘ g.polyRecover = x := by
    funext k
    apply hj
    have h' : aeval (j ∘ V) ∘ g.polyRecover = entries ar := by
      rw [hv, g.polyRecover_eval, g.recover_parameters hx]
    exact (comp_aeval_apply V j (g.polyRecover k)).trans
      ((congrFun h' k).trans (congrFun ex k).symm)
  have et : aeval t ∘ g.polyRecover = entries a := by
    unfold t
    rw [← ev]
    funext k
    exact (comp_aeval_apply V ρ (g.polyRecover k)).symm.trans
      ((congrArg ρ (congrFun eq k)).trans (congrFun ey k))
  have hp := g.keep_of_recover (a := a) U ((g.polyRecover_eval t).symm.trans et)
  have ht' : ρ ∘ c = t := by
    rw [show c = _ from rfl, g.mixed_map, ev, ew]
    funext k
    exact (g.mixed_switch t t k).elim And.left And.left
  have ej : j ∘ c = g.mixedTuple (g.parameters X ar) (g.parameters Y ar) := by
    rw [show c = _ from rfl, g.mixed_map, hv, hw]
  have hc : ¬AlgebraicIndependent K c := by
    intro h
    have h' := h.map (f := j) hj.injOn
    rw [ej] at h'
    exact g.mixed_dependent q X Y hx hy rx ry ne h'
  have hn : ¬AlgebraicIndependent K t := by
    intro h
    rw [← ht'] at h
    exact hc (AlgebraicIndependent.of_comp ρ h)
  have hc' := g.card_slot ((rk_nonneg _).trans_eq rx)
  rw [q.zero, add_zero] at hc'
  have hle := (height_parameters g.polyRecover t (Int.ofNat_injective hc')
    (by rw [et]; exact ht) hn).1
  have hk : entryIdeal K (g.mixedTuple (g.parameters X ar) (g.parameters Y ar)) =
      entryIdeal K t := by
    rw [← ej]
    ext p
    change aeval (j ∘ c) p = 0 ↔ aeval t p = 0
    have hj' : aeval (j ∘ c) p = j (aeval c p) := (comp_aeval_apply c j p).symm
    rw [hj', map_eq_zero_iff j hj]
    refine ⟨fun h => ?_, same_kernel ρ t hle c ht' hc p⟩
    rw [← ht']
    exact (comp_aeval_apply c ρ p).symm.trans ((congrArg ρ h).trans (map_zero _))
  refine ⟨hp, ?_, hle, hk⟩
  obtain ⟨σ, hσ⟩ := Moving.move_tuple_of_ker ((entryIdeal_map _ i).trans hk)
  have hr : rk (g.packet U) = r := by
    rw [← g.rank_inside U, g.rank_inside X, rx]
  apply attained_ne_of_morphism (show Balanced a (g.packet U) from ⟨hp, by rw [hr, q.zero]⟩)
  exact g.mixed_critical X Y hx hy (rx.trans ry.symm) ne U hp (σ.toAlgHom.comp i) (funext hσ)

end PacketChart

end ThreePlane.Exchange
