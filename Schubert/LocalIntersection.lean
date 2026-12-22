module

public import Schubert.MarkedIncidence

@[expose] public section

/-! # Intersections above the line locus

Over an augmented local algebra, a common unimodular vector generates
the entire intersection if the two special fibers meet in a line.
A simultaneous system of projected equations and one linear form has
injective reduction. A left inverse lifts, so this system has no hidden
kernel over a nonreduced algebra.
-/

noncomputable section
namespace Schubert.Global
open Module Descent Matrix

variable {K R α β : Type*} [Field K] [CommRing R] [Algebra K R]
  (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

include hρ in
private theorem lift_injective {I J : Type*} [Fintype I] [Fintype J]
    (F : (I → R) →ₗ[R] (J → R))
    (red : ∀ u, (∀ j, ρ (F u j) = 0) → ∀ i, ρ (u i) = 0) :
    Function.Injective F := by
  classical
  let A := F.toMatrix'
  have inj : Function.Injective (A.map ρ.toRingHom).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    let v := algebraMap K R ∘ u
    have hv : ρ.toRingHom ∘ v = u := funext fun _ => ρ.commutes _
    have eq (j : J) : ρ (F v j) = 0 := by
      have h := ρ.toRingHom.map_mulVec A v j
      rw [hv,show A *ᵥ v = F v from LinearMap.toMatrix'_mulVec F v] at h
      exact h.trans (congrFun hu j)
    exact hv.symm.trans (funext (red v eq))
  obtain ⟨L,hL⟩ := (A.map ρ.toRingHom).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  have h := congrArg LinearMap.toMatrix' hL
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at h
  let B := L.toMatrix'.map (algebraMap K R)
  have lift : B.map ρ.toRingHom = L.toMatrix' := Matrix.ext fun _ _ => ρ.commutes _
  have unit : IsUnit (B * A).det := by
    apply hρ
    rw [ρ.map_det]
    change ((B * A).map ρ.toRingHom).det ≠ 0
    rw [Matrix.map_mul,lift,h,det_one]
    exact one_ne_zero
  have left : ((B * A)⁻¹ * B) * A = 1 := by
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ unit
  have li : Function.LeftInverse ((B * A)⁻¹ * B).mulVec F := by
    intro u
    rw [← show A *ᵥ u = F u from LinearMap.toMatrix'_mulVec F u, mulVec_mulVec, left,one_mulVec]
  exact li.injective

private theorem residual_equation {V : Type*} [AddCommGroup V] [Module R V]
    {n : ℕ} (H : Grassmannian R V n) :
    ∃ A : V →ₗ[R] V, (∀ x, x - A x ∈ H.toSubmodule) ∧ ∀ x ∈ H.toSubmodule, A x = 0 := by
  obtain ⟨s,hs⟩ := H.toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
  refine ⟨s.comp H.toSubmodule.mkQ, fun x => ?_, fun x hx => ?_⟩
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    change H.toSubmodule.mkQ (x - s (H.toSubmodule.mkQ x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs _).symm
  · have zero : H.toSubmodule.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [LinearMap.comp_apply,zero,map_zero]

private theorem reduced_mem {U : Submodule R ((α → R) × (β → R))}
    {U₀ : Submodule K ((α → K) × (β → K))} (hu : Reduces ρ U U₀)
    (x v : (α → R) × (β → R)) (h : x - v ∈ U)
    (hv : mapAmbient ρ.toRingHom v = 0) : mapAmbient ρ.toRingHom x ∈ U₀ := by
  have e : mapAmbient ρ.toRingHom (x - v) = mapAmbient ρ.toRingHom x - mapAmbient ρ.toRingHom v :=
    Prod.ext (funext fun _ => map_sub _ _ _) (funext fun _ => map_sub _ _ _)
  rw [hv,sub_zero] at e
  exact (Set.ext_iff.mp hu _).mp ⟨x-v,h,e⟩

variable [Fintype α] [Fintype β]

private theorem line_zero {U : Submodule K ((α → K) × (β → K))} (line : finrank K U = 1)
    (x : (α → R) × (β → R)) (hx : mapAmbient ρ.toRingHom x ∈ U)
    (g : ((α → R) × (β → R)) →ₗ[R] R) (hg : g x = 1)
    (v : (α → R) × (β → R)) (hv : mapAmbient ρ.toRingHom v ∈ U)
    (hz : ρ (g v) = 0) : mapAmbient ρ.toRingHom v = 0 := by
  have ne : mapAmbient ρ.toRingHom x ≠ 0 := by
    intro h
    have := reduce_functional ρ x h g
    rw [hg,map_one] at this
    exact one_ne_zero this
  rw [eq_span_singleton_of_mem_of_finrank_eq_one line hx ne] at hv
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
  have comm : mapAmbient ρ.toRingHom (algebraMap K R c • x - v) =
      c • mapAmbient ρ.toRingHom x - mapAmbient ρ.toRingHom v := by
    apply Prod.ext <;> funext i <;>
      simp [mapAmbient,smul_eq_mul]
  rw [hc,sub_self] at comm
  have eq := reduce_functional ρ _ comm g
  rw [map_sub,map_smul,smul_eq_mul,hg,mul_one,map_sub,hz,sub_zero,ρ.commutes] at eq
  change c = 0 at eq
  rw [← hc,eq,zero_smul]


include hρ

/-- Above a line intersection in the special fiber, each common
unimodular vector generates the whole intersection over the test ring. -/
theorem intersection_span {m n : ℕ} (H : Plane R α β m) (P : Plane R α β n)
    (H₀ P₀ : Submodule K ((α → K) × (β → K)))
    (rh : Reduces ρ H.toSubmodule H₀) (rp : Reduces ρ P.toSubmodule P₀)
    (line : finrank K (H₀ ⊓ P₀ : Submodule K _) = 1)
    (x : (α → R) × (β → R)) (hx : x ∈ H.toSubmodule ⊓ P.toSubmodule)
    (g : ((α → R) × (β → R)) →ₗ[R] R) (hg : g x = 1) :
    H.toSubmodule ⊓ P.toSubmodule = Submodule.span R {x} := by
  obtain ⟨A,rA,hA⟩ := residual_equation H
  obtain ⟨B,rB,hB⟩ := residual_equation P
  let e := LinearEquiv.sumArrowLequivProdArrow α β R R
  let rows : ((α ⊕ β) ⊕ (α ⊕ β)) ⊕ Unit →
      ((α → R) × (β → R)) →ₗ[R] R :=
    Sum.elim (Sum.elim
      (fun j => (LinearMap.proj j).comp (e.symm.toLinearMap.comp A))
      (fun j => (LinearMap.proj j).comp (e.symm.toLinearMap.comp B))) (fun _ => g)
  let F := LinearMap.pi rows
  have x₀ : mapAmbient ρ.toRingHom x ∈ (H₀ ⊓ P₀ : Submodule K _) :=
    ⟨(Set.ext_iff.mp rh _).mp ⟨x,hx.1,rfl⟩, (Set.ext_iff.mp rp _).mp ⟨x,hx.2,rfl⟩⟩
  have inj : Function.Injective (F.comp e.toLinearMap) := by
    apply lift_injective ρ hρ
    intro u hu
    have az : mapAmbient ρ.toRingHom (A (e u)) = 0 :=
      Prod.ext (funext fun i => hu (.inl (.inl (.inl i))))
        (funext fun i => hu (.inl (.inl (.inr i))))
    have bz : mapAmbient ρ.toRingHom (B (e u)) = 0 :=
      Prod.ext (funext fun i => hu (.inl (.inr (.inl i))))
        (funext fun i => hu (.inl (.inr (.inr i))))
    have vh := reduced_mem ρ rh _ _ (rA (e u)) az
    have vp := reduced_mem ρ rp _ _ (rB (e u)) bz
    have z := line_zero ρ line x x₀ g hg (e u) ⟨vh,vp⟩ (hu (.inr ()))
    rintro (i|i)
    · exact congrArg (fun p => p.1 i) z
    · exact congrArg (fun p => p.2 i) z
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  intro v hv
  refine Submodule.mem_span_singleton.mpr ⟨g v,?_⟩
  apply e.symm.injective
  apply inj
  change F (e (e.symm (g v • x))) = F (e (e.symm v))
  rw [e.apply_symm_apply,e.apply_symm_apply]
  funext j
  rcases j with ((j|j)|_)
  · change e.symm (A (g v • x)) j = e.symm (A v) j
    rw [map_smul,hA x hx.1,hA v hv.1,smul_zero]
  · change e.symm (B (g v • x)) j = e.symm (B v) j
    rw [map_smul,hB x hx.2,hB v hv.2,smul_zero]
  · change g (g v • x) = g v
    rw [map_smul,hg,smul_eq_mul,mul_one]

end Schubert.Global
