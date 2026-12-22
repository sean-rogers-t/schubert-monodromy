module

public import Schubert.GlobalProjection

@[expose] public section

/-! # Global intersections in the corank at most one locus

Over arbitrary commutative rings, a marked line in the intersection
equals the full intersection if this holds in all field-valued fibers.
Reduction of a stacked system suffices because a matrix of full column
rank in each residue field has a left inverse over the original ring.
-/

noncomputable section
namespace Schubert.Global
open Module Descent Matrix

universe u

variable {R : Type u} [CommRing R] {S α β : Type*} [CommRing S]
  [Fintype α] [Fintype β] {m n : ℕ}

/-- The scalars for which a left inverse up to that scalar exists form an
ideal. Modulo each maximal ideal a lifted left inverse has unit determinant
after multiplication by the original matrix. Its adjugate supplies a scalar
outside that maximal ideal. -/
theorem matrix_leftInverse_of_fields {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix J I R)
    (h : ∀ (K : Type u) [Field K] (φ : R →+* K), Function.Injective (A.map φ).mulVecLin) :
    ∃ B : Matrix I J R, B * A = 1 := by
  classical
  let D : Ideal R :=
    { carrier := {r | ∃ B : Matrix I J R, B * A = r • (1 : Matrix I I R)}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro a b ⟨B,hB⟩ ⟨C,hC⟩
        exact ⟨B+C,by rw [Matrix.add_mul,hB,hC,add_smul]⟩
      smul_mem' := by
        rintro a b ⟨B,hB⟩
        refine ⟨a • B,?_⟩
        rw [Matrix.smul_mul,hB,smul_smul,smul_eq_mul] }
  suffices one : (1 : R) ∈ D by
    obtain ⟨B,hB⟩ := one
    exact ⟨B,hB.trans (one_smul _ _)⟩
  by_contra bad
  have proper : D ≠ ⊤ := by intro he; exact bad (he.symm ▸ Submodule.mem_top)
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal D proper
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  obtain ⟨L,hL⟩ := (A.map φ).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h _ φ))
  have hl := congrArg LinearMap.toMatrix' hL
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at hl
  choose f hf using (Ideal.Quotient.mk_surjective (I:=M))
  let B := L.toMatrix'.map f
  have lift : B.map φ = L.toMatrix' := Matrix.ext fun _ _ => hf _
  have mem : (B * A).det ∈ D := by
    exact ⟨(B * A).adjugate * B,by rw [Matrix.mul_assoc, Matrix.adjugate_mul]⟩
  have zero : φ (B * A).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le mem)
  rw [φ.map_det] at zero
  change ((B * A).map φ).det = 0 at zero
  rw [Matrix.map_mul,lift,hl,det_one] at zero
  exact one_ne_zero zero

/-- Complementary projection with kernel the given plane. -/
def residualProj (H : Plane R α β m) :
    ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R)) :=
  let hs := H.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
  hs.choose.comp H.toSubmodule.mkQ

omit [Fintype α] [Fintype β] in
theorem residualProj_mem (H : Plane R α β m) (x : (α → R) × (β → R)) :
    x - residualProj H x ∈ H.toSubmodule := by
  let hs := H.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change H.toSubmodule.mkQ (x - residualProj H x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hs.choose_spec _).symm

omit [Fintype α] [Fintype β] in
theorem residualProj_zero (H : Plane R α β m) (x : (α → R) × (β → R))
    (hx : x ∈ H.toSubmodule) : residualProj H x = 0 := by
  have eq : H.toSubmodule.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  simp only [residualProj,LinearMap.comp_apply,eq,map_zero]

def mapEnd (φ : R →+* S) (A : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) :
    ((α → S) × (β → S)) →ₗ[S] ((α → S) × (β → S)) := by
  classical
  let : Algebra R S := φ.toAlgebra
  let e := ambientTensor R S α β
  exact e.toLinearMap.comp ((A.baseChange S).comp e.symm.toLinearMap)

theorem mapEnd_apply (φ : R →+* S)
    (A : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) (x : (α → R) × (β → R)) :
    mapEnd φ A (mapAmbient φ x) = mapAmbient φ (A x) := by
  classical
  let : Algebra R S := φ.toAlgebra
  let e := ambientTensor R S α β
  change e (A.baseChange S (e.symm (mapAmbient (algebraMap R S) x))) =
    mapAmbient (algebraMap R S) (A x)
  rw [← ambientTensor_one, ← ambientTensor_one,show ambientTensor R S α β = e from rfl,
    e.symm_apply_apply,LinearMap.baseChange_tmul]

theorem ker_mapEnd_residualProj (φ : R →+* S) (H : Plane R α β m) :
    LinearMap.ker (mapEnd φ (residualProj H)) = (mapPlane φ H).toSubmodule := by
  classical
  let : Algebra R S := φ.toAlgebra
  let A := mapEnd φ (residualProj H)
  have full : Submodule.span S (Set.range (mapAmbient (α:=α) (β:=β) φ)) = ⊤ := by
    let e := ambientTensor R S α β
    have he : (⊤ : Submodule R ((α → R) × (β → R))).baseChange S = ⊤ :=
      Submodule.baseChange_top S
    have hm := congrArg (Submodule.map e.toLinearMap) he
    rw [Submodule.baseChange_eq_span,Submodule.map_span,Submodule.map_top,Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective,LinearMap.coe_range,← Set.range_comp] at hm
    have eq : e.toLinearMap ∘ TensorProduct.mk R S ((α → R) × (β → R)) 1 =
        mapAmbient (α:=α) (β:=β) φ := funext (ambientTensor_one R S α β)
    rw [eq] at hm
    exact hm
  have mem : ∀ x, x - A x ∈ (mapPlane φ H).toSubmodule := by
    suffices h : Submodule.span S (Set.range (mapAmbient (α:=α) (β:=β) φ)) ≤
        (mapPlane φ H).toSubmodule.comap (LinearMap.id - A) by
      intro x
      exact h (show x ∈ Submodule.span S (Set.range (mapAmbient (α:=α) (β:=β) φ))
        by rw [full]; exact Submodule.mem_top)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change mapAmbient φ x - mapEnd φ (residualProj H) (mapAmbient φ x) ∈
      Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (H.toSubmodule : Set _))
    rw [mapEnd_apply]
    exact Submodule.subset_span ⟨_,residualProj_mem H x,
      Prod.ext (funext fun _ => map_sub _ _ _) (funext fun _ => map_sub _ _ _)⟩
  apply le_antisymm
  · intro x hx
    have hz : A x = 0 := hx
    simpa only [hz,sub_zero] using mem x
  · change Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (H.toSubmodule : Set _)) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change mapEnd φ (residualProj H) (mapAmbient φ x) = 0
    rw [mapEnd_apply,residualProj_zero H x hx]
    exact Prod.ext (funext fun _ => map_zero _) (funext fun _ => map_zero _)

def residualPair (H : Plane R α β m) (P : Plane R α β n) :=
  (residualProj H).prod (residualProj P)

def mapResidualPair (φ : R →+* S) (H : Plane R α β m) (P : Plane R α β n) :=
  (mapEnd φ (residualProj H)).prod (mapEnd φ (residualProj P))

theorem ker_mapResidualPair (φ : R →+* S) (H : Plane R α β m) (P : Plane R α β n) :
    LinearMap.ker (mapResidualPair φ H P) =
      (mapPlane φ H).toSubmodule ⊓ (mapPlane φ P).toSubmodule := by
  rw [mapResidualPair,LinearMap.ker_prod,ker_mapEnd_residualProj,ker_mapEnd_residualProj]

omit [Fintype α] [Fintype β] in
theorem ker_residualProj (H : Plane R α β m) :
    LinearMap.ker (residualProj H) = H.toSubmodule := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    simpa only [hx,sub_zero] using residualProj_mem H x
  · exact fun x hx => residualProj_zero H x hx

omit [Fintype α] [Fintype β] in
theorem ker_residualPair (H : Plane R α β m) (P : Plane R α β n) :
    LinearMap.ker (residualPair H P) = H.toSubmodule ⊓ P.toSubmodule := by
  rw [residualPair,LinearMap.ker_prod,ker_residualProj,ker_residualProj]


/-- Fiberwise split injections of rectangular coordinate systems split
globally. The comparison equation is needed only on vectors over R. -/
theorem linear_leftInverse_of_fields {I J : Type*} [Fintype I] [Fintype J]
    (F : (I → R) →ₗ[R] (J → R))
    (h : ∀ (K : Type u) [Field K] (φ : R →+* K),
      ∃ G : (I → K) →ₗ[K] (J → K), Function.Injective G ∧
        ∀ x, G (φ ∘ x) = φ ∘ (F x)) :
    ∃ B : (J → R) →ₗ[R] (I → R), B.comp F = LinearMap.id := by
  classical
  let A := F.toMatrix'
  have inj (K : Type u) [Field K] (φ : R →+* K) : Function.Injective (A.map φ).mulVecLin := by
    obtain ⟨G,hG,eq⟩ := h K φ
    have e : (A.map φ).mulVecLin = G := by
      apply (Pi.basisFun K I).ext
      intro i
      let v := Pi.basisFun R I i
      have em : φ ∘ v = Pi.basisFun K I i := by
        funext j
        by_cases h : j = i <;> simp [v,Pi.basisFun_apply,h]
      rw [← em,eq]
      funext j
      have hm := φ.map_mulVec A v j
      rw [show A *ᵥ v = F v from LinearMap.toMatrix'_mulVec F v] at hm
      exact hm.symm
    rwa [e]
  obtain ⟨B,hB⟩ := matrix_leftInverse_of_fields A inj
  refine ⟨B.mulVecLin,?_⟩
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,LinearMap.toMatrix'_id]
  exact hB

private def stacked (A B C : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) :
    (α ⊕ β → R) →ₗ[R] (((α ⊕ β) ⊕ (α ⊕ β)) ⊕ (α ⊕ β) → R) :=
  let e := LinearEquiv.sumArrowLequivProdArrow α β R R
  let row := fun (D : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) j =>
    (LinearMap.proj j).comp (e.symm.toLinearMap.comp (D.comp e.toLinearMap))
  LinearMap.pi (Sum.elim (Sum.elim (row A) (row B)) (row C))

omit [Fintype α] [Fintype β] in
private theorem stacked_zero
    (A B C : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) (x : α ⊕ β → R) :
    stacked A B C x = 0 ↔
      let e := LinearEquiv.sumArrowLequivProdArrow α β R R
      A (e x) = 0 ∧ B (e x) = 0 ∧ C (e x) = 0 := by
  let e := LinearEquiv.sumArrowLequivProdArrow α β R R
  constructor
  · intro hz
    exact ⟨Prod.ext (funext fun i => congrFun hz (.inl (.inl (.inl i))))
        (funext fun i => congrFun hz (.inl (.inl (.inr i)))),
      Prod.ext (funext fun i => congrFun hz (.inl (.inr (.inl i))))
        (funext fun i => congrFun hz (.inl (.inr (.inr i)))),
      Prod.ext (funext fun i => congrFun hz (.inr (.inl i)))
        (funext fun i => congrFun hz (.inr (.inr i)))⟩
  · rintro ⟨a,b,c⟩
    funext j
    rcases j with ((j|j)|j)
    · change e.symm (A (e x)) j = 0
      rw [a,map_zero]; rfl
    · change e.symm (B (e x)) j = 0
      rw [b,map_zero]; rfl
    · change e.symm (C (e x)) j = 0
      rw [c,map_zero]; rfl

private theorem stacked_map (φ : R →+* S)
    (A B C : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) (x : α ⊕ β → R) :
    stacked (mapEnd φ A) (mapEnd φ B) (mapEnd φ C) (φ ∘ x) = φ ∘ stacked A B C x := by
  let e := LinearEquiv.sumArrowLequivProdArrow α β R R
  let f := LinearEquiv.sumArrowLequivProdArrow α β S S
  have comp (D : ((α → R) × (β → R)) →ₗ[R] ((α → R) × (β → R))) (j : α ⊕ β) :
      f.symm (mapEnd φ D (f (φ ∘ x))) j = φ (e.symm (D (e x)) j) := by
    change f.symm (mapEnd φ D (mapAmbient φ (e x))) j = _
    rw [mapEnd_apply]
    cases j <;> rfl
  funext j
  rcases j with ((j|j)|j)
  · exact comp A j
  · exact comp B j
  · exact comp C j

/-- A global marked line exhausts the intersection, over arbitrary test
rings. The corank bound is imposed after each base change to a field.
No assertion is made that kernels commute with arbitrary base change. -/
theorem line_eq_intersection_global
    (pos : 0 < Fintype.card α + Fintype.card β)
    (H : Plane R α β m) (P : Plane R α β n) (L : Line R α β)
    (hL : L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule)
    (h : ∀ (K : Type u) [Field K] (φ : R →+* K), finrank K
      ((mapPlane φ H).toSubmodule ⊓ (mapPlane φ P).toSubmodule : Submodule K _) ≤ 1) :
    L.toSubmodule = H.toSubmodule ⊓ P.toSubmodule := by
  let A := residualProj H
  let B := residualProj P
  let C := LinearMap.id - residualProj L
  have inj : Function.Injective (stacked A B C) := by
    suffices inv : ∃ D, D ∘ₗ stacked A B C = LinearMap.id by
      obtain ⟨D,hD⟩ := inv
      exact (show Function.LeftInverse D (stacked A B C) from
        fun x => DFunLike.congr_fun hD x).injective
    apply linear_leftInverse_of_fields
    intro K _ φ
    refine ⟨stacked (mapEnd φ A) (mapEnd φ B) (mapEnd φ C),?_,stacked_map φ A B C⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,b,c⟩ := (stacked_zero _ _ _ x).mp hx
    let e := LinearEquiv.sumArrowLequivProdArrow α β K K
    have el : (mapPlane φ L).toSubmodule =
        (mapPlane φ H).toSubmodule ⊓ (mapPlane φ P).toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact le_inf (mapPlane_mono φ (hL.trans inf_le_left))
          (mapPlane_mono φ (hL.trans inf_le_right))
      · rw [line_dim pos]
        exact h K φ
    have mem : e x ∈ (mapPlane φ L).toSubmodule := by
      rw [el,← ker_mapResidualPair]
      exact Prod.ext a b
    have fixed : (mapPlane φ L).toSubmodule ≤ LinearMap.ker (mapEnd φ C - LinearMap.id) := by
      change Submodule.span K (mapAmbient (α:=α) (β:=β) φ '' (L.toSubmodule : Set _)) ≤ _
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      change mapEnd φ C (mapAmbient φ y) - mapAmbient φ y = 0
      rw [mapEnd_apply,show C y = y by
        rw [show C = LinearMap.id - residualProj L from rfl,
          LinearMap.sub_apply,LinearMap.id_apply,residualProj_zero L y hy,sub_zero], sub_self]
    have eq : mapEnd φ C (e x) = e x := sub_eq_zero.mp (fixed mem)
    exact e.injective (eq.symm.trans (c.trans (map_zero e).symm))
  refine le_antisymm hL ?_
  intro x hx
  have a := residualProj_zero H x hx.1
  have b := residualProj_zero P x hx.2
  let y := x - residualProj L x
  have yl : y ∈ L.toSubmodule := residualProj_mem L x
  have ya := residualProj_zero H y (hL yl).1
  have yb := residualProj_zero P y (hL yl).2
  have cy : C y = y := by
    change y - residualProj L y = y
    rw [residualProj_zero L y yl,sub_zero]
  let e := LinearEquiv.sumArrowLequivProdArrow α β R R
  have zero : stacked A B C (e.symm (x - y)) = 0 := by
    apply (stacked_zero _ _ _ _).mpr
    change A (e (e.symm (x-y))) = 0 ∧ B (e (e.symm (x-y))) = 0 ∧ C (e (e.symm (x-y))) = 0
    rw [e.apply_symm_apply,map_sub A x y,map_sub B x y,map_sub C x y,cy]
    exact ⟨by rw [show A x = 0 from a,show A y = 0 from ya,sub_zero],
      by rw [show B x = 0 from b,show B y = 0 from yb,sub_zero],sub_self _⟩
  have eq : x = y := sub_eq_zero.mp <| e.symm.injective <|
    (inj (zero.trans (map_zero _).symm)).trans (map_zero e.symm).symm
  exact eq.symm ▸ yl

end Schubert.Global

