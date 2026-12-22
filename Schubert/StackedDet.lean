module

public import Schubert.GlobalIntersection
public import Schubert.RankOneDet
public import Schubert.LocalLine

@[expose] public section

/-! # Unmarked equations over arbitrary local rings

Test the determinants of all square systems whose rows are sums of
a form killing H and a form killing P. In coordinates these are the
maximal-minor equations for V → V/H ⊕ V/P, with no auxiliary mark.
-/

noncomputable section
namespace Schubert.Global
open Module Descent

variable {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β] {m n : ℕ}

abbrev Space (R α β : Type*) := (α → R) × (β → R)
abbrev Op (R α β : Type*) [CommRing R] := Space R α β →ₗ[R] Space R α β

def Determinantal (H : Plane R α β m) (P : Plane R α β n) : Prop :=
  ∀ B C : Op R α β, H.toSubmodule ≤ LinearMap.ker B → P.toSubmodule ≤ LinearMap.ker C →
    LinearMap.det (B+C) = 0

omit [Fintype α] [Fintype β] in
theorem stacked_singular (H : Plane R α β m) (P : Plane R α β n)
    (h : Determinantal H P)
    (B : Space R α β × Space R α β →ₗ[R] Space R α β) :
    LinearMap.det (B.comp (residualPair H P)) = 0 := by
  let A := (B.comp (LinearMap.inl R _ _)).comp (residualProj H)
  let C := (B.comp (LinearMap.inr R _ _)).comp (residualProj P)
  have eq : B.comp (residualPair H P) = A+C := by
    apply LinearMap.ext
    intro x
    change B (_,_) = B (_,0) + B (0,_)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    rfl
  rw [eq]
  apply h
  · intro x hx
    change B (residualProj H x,0) = 0
    rw [residualProj_zero H x hx]
    exact map_zero B
  · intro x hx
    change B (0,residualProj P x) = 0
    rw [residualProj_zero P x hx]
    exact map_zero B

variable (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
  (pos : 0 < Fintype.card α + Fintype.card β)

private theorem reduce_form (x : (α → R) × (β → R)) (h : mapAmbient ρ x = 0)
    (φ : ((α → R) × (β → R)) →ₗ[R] R) : ρ (φ x) = 0 := by
  classical
  have top (i : α) : ρ (x.1 i) = 0 := congrArg (fun p ↦ p.1 i) h
  have bot (i : β) : ρ (x.2 i) = 0 := congrArg (fun p ↦ p.2 i) h
  have expand : x = (∑ i, x.1 i • (Pi.single i (1 : R), (0 : β → R))) +
      ∑ j, x.2 j • ((0 : α → R), Pi.single j (1 : R)) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, map_mul, top, bot, zero_mul,
    Finset.sum_const_zero, zero_add]


include hρ pos in
theorem local_generator (L : Line R α β) :
    ∃ x ∈ L.toSubmodule, ∃ g : ((α → R) × (β → R)) →ₗ[R] R, g x = 1 := by
  have h : ∃ x ∈ L.toSubmodule, mapAmbient ρ x ≠ 0 := by
    by_contra! bad
    have sub : (mapPlane ρ L).toSubmodule ≤ ⊥ := by
      change Submodule.span K (mapAmbient (α:=α) (β:=β) ρ '' (L.toSubmodule : Set _)) ≤ ⊥
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact bad x hx
    have dim := line_dim pos (mapPlane ρ L)
    rw [bot_unique sub,finrank_bot] at dim
    exact Nat.zero_ne_one dim
  obtain ⟨x,hx,ne⟩ := h
  have hn : ∃ f : ((α → R) × (β → R)) →ₗ[R] R, ρ (f x) ≠ 0 := by
    by_contra! bad
    apply ne
    apply Prod.ext
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.fst R _ _))
    · exact funext fun i => bad ((LinearMap.proj i).comp (LinearMap.snd R _ _))
  obtain ⟨f,hf⟩ := hn
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv'.mp (hρ _ hf)
  exact ⟨x,hx,t • f,ht⟩

include hρ pos in
theorem det_of_line (H : Plane R α β m) (P : Plane R α β n)
    (L : Line R α β) (h : L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule) :
    Determinantal H P := by
  obtain ⟨x,hx,g,hg⟩ := local_generator ρ hρ pos L
  intro B C hb hc
  have hz : (B+C) x = 0 := by
    rw [LinearMap.add_apply,show B x = 0 from hb (h hx).1,show C x = 0 from hc (h hx).2,zero_add]
  exact singular_of_primitive (B+C) x g hz hg LinearMap.id

theorem reduced_kernel (H : Plane R α β m) (P : Plane R α β n)
    (x : Space R α β)
    (r : ∀ g : Space R α β × Space R α β →ₗ[R] R, ρ (g (residualPair H P x)) = 0) :
    mapAmbient ρ x ∈ (mapPlane ρ H).toSubmodule ⊓ (mapPlane ρ P).toSubmodule := by
  rw [← ker_mapResidualPair,LinearMap.mem_ker]
  apply Prod.ext
  · change mapEnd ρ (residualProj H) (mapAmbient ρ x) = 0
    rw [mapEnd_apply]
    apply Prod.ext
    · exact funext fun i => r (((LinearMap.proj i).comp (LinearMap.fst R _ _)).comp
        (LinearMap.fst R _ _))
    · exact funext fun i => r (((LinearMap.proj i).comp (LinearMap.snd R _ _)).comp
        (LinearMap.fst R _ _))
  · change mapEnd ρ (residualProj P) (mapAmbient ρ x) = 0
    rw [mapEnd_apply]
    apply Prod.ext
    · exact funext fun i => r (((LinearMap.proj i).comp (LinearMap.fst R _ _)).comp
        (LinearMap.snd R _ _))
    · exact funext fun i => r (((LinearMap.proj i).comp (LinearMap.snd R _ _)).comp
        (LinearMap.snd R _ _))

theorem separating_form (U : Submodule K (Space K α β)) (h : finrank K U = 1) :
    ∃ f : Space R α β →ₗ[R] R, ∀ x : Space R α β, mapAmbient ρ x ∈ U → ρ (f x) = 0 →
      ∀ g : Space R α β →ₗ[R] R, ρ (g x) = 0 := by
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank K U by omega)
  have ne : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  have pair : ∃ (f : Space R α β →ₗ[R] R) (g : Space K α β →ₗ[K] K),
      g v.val ≠ 0 ∧ ∀ x, ρ (f x) = g (mapAmbient ρ x) := by
    by_contra! bad
    apply ne
    apply Prod.ext
    · exact funext fun i => by
        by_contra hn
        obtain ⟨_,h⟩ := bad ((LinearMap.proj i).comp (LinearMap.fst R _ _))
          ((LinearMap.proj i).comp (LinearMap.fst K _ _)) hn
        exact h rfl
    · exact funext fun i => by
        by_contra hn
        obtain ⟨_,h⟩ := bad ((LinearMap.proj i).comp (LinearMap.snd R _ _))
          ((LinearMap.proj i).comp (LinearMap.snd K _ _)) hn
        exact h rfl
  obtain ⟨f,g,hg,eq⟩ := pair
  refine ⟨f,fun x hx hz => reduce_form ρ x ?_⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one h v.property ne] at hx
  obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp hx
  rw [eq,← he,map_smul,smul_eq_mul] at hz
  rw [← he,(mul_eq_zero.mp hz).resolve_right hg,zero_smul]

variable (sur : Function.Surjective ρ)

include hρ sur in
theorem det_meets (H : Plane R α β m) (P : Plane R α β n) (h : Determinantal H P) :
    Meets (mapPlane ρ H).toSubmodule (mapPlane ρ P).toSubmodule := by
  by_contra e
  obtain ⟨B,hB⟩ := unit_minor ρ sur hρ (residualPair H P) (by
    intro x hx
    have hm := reduced_kernel ρ H P x hx
    exact reduce_form ρ x (Classical.byContradiction fun ne => e ⟨_,hm.2,hm.1,ne⟩))
  rw [stacked_singular H P h B] at hB
  have : Nontrivial R := ρ.domain_nontrivial
  exact not_isUnit_zero hB

include hρ sur in
theorem line_of_det (H : Plane R α β m) (P : Plane R α β n) (h : Determinantal H P)
    (line : finrank K ((mapPlane ρ H).toSubmodule ⊓ (mapPlane ρ P).toSubmodule :
      Submodule K _) = 1) :
    ∃ L : Line R α β, L.toSubmodule = H.toSubmodule ⊓ P.toSubmodule := by
  obtain ⟨f,hf⟩ := separating_form ρ _ line
  obtain ⟨B,v,unit⟩ := rankOne_unit ρ sur hρ (residualPair H P) f
    (fun x hx => hf x (reduced_kernel ρ H P x hx))
  obtain ⟨x,g,hg,hx⟩ := rankOne_span _ (stacked_singular H P h) ⟨B,v,f,unit⟩
  obtain ⟨L,he⟩ := line_span x g hg
  exact ⟨L,he.trans (hx.symm.trans (ker_residualPair H P))⟩

end Schubert.Global
