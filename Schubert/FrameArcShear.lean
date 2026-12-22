module

public import Schubert.FrameArcGeneric
public import Schubert.SurvivingPivot
public import Schubert.GenericPivotLifts

@[expose] public section

/-! # Ambient and column shears of framed inputs

A shift in the graph and a translation of each normalized marker have
a target velocity independent of the chosen lift. It is an ambient
linear action plus an infinitesimal change of basis within each input.
Thus it lies in the image of the differential at any marked solution.
-/

noncomputable section
namespace Schubert.FrameArc
open FrameMap FrameInputs Intrinsic Matrix Reindex

variable {K E α β ι : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype α] {d : ι → ℕ}

def shear (y : Target K α β d) (A : Matrix β α K) (l : ∀ i, Fin (d i) → K) :
    Target K α β d :=
  ((fun i => A *ᵥ y.2.1 i + y.2.2.2 i *ᵥ l i), (fun i => y.2.2.1 i *ᵥ l i), 0,
    fun i => A * y.2.2.1 i)

theorem shear_linear (z : Source K α β d) (A : Matrix β α K) (l : ∀ i, Fin (d i) → K) :
    differential z ((A,l),0) = shear (forget z) A l := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i
    simp [lin,forget,shear,dw0,add_mulVec,← mulVec_mulVec,add_assoc]
  · funext i
    simp [lin,forget,shear,dw0]
  · funext i
    simp [lin,forget,shear]

theorem shear_extension (y : Target K α β d) (A : Matrix β α K) (l : ∀ i, Fin (d i) → K) :
    mapTarget E (shear y A l) =
      shear (mapTarget E y) (A.map (algebraMap K E)) (fun i => algebraMap K E ∘ l i) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i r
    simp [mapTarget,shear,Matrix.mulVec,dotProduct]
  · funext i r
    simp [mapTarget,shear,Matrix.mulVec,dotProduct]
  · funext i
    exact Matrix.ext fun r j => map_zero (algebraMap K E)
  · funext i
    ext r j
    simp [mapTarget,shear,Matrix.mul_apply]

theorem shear_fits (y : Target K α β d) (A : Matrix β α K) (l : ∀ i, Fin (d i) → K)
    (H : Submodule K (Ambient K α β)) : shear y A l ∈ allowed H y := by
  let P : Ambient K α β →ₗ[K] Ambient K α β :=
    (LinearMap.inr K _ _).comp (A.mulVecLin.comp (LinearMap.fst K _ _))
  refine ⟨P,?_⟩
  rintro i ⟨c,t⟩ _
  apply (le_sup_right : planes y i ≤ H ⊔ planes y i)
  refine ⟨(0,c • l i),?_⟩
  change _ = _ - ((0 : α → K),A *ᵥ (frame y i (c,t)).1)
  simp [shear,frame_apply,Prod.mk_sub_mk,mulVec_add,mulVec_smul,← mulVec_mulVec,smul_add,
    add_sub_add_right_eq_sub,add_sub_cancel_left]

omit [Fintype α] in
theorem allowed_back (y dy : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (H : Submodule K (Ambient K α β))
    (h : rearrange dy p q ∈ allowed (H.map (Reindex.rows K p).toLinearMap) (rearrange y p q)) :
    dy ∈ allowed H y := by
  let e := Reindex.rows K p
  obtain ⟨T,hT⟩ := h
  refine ⟨e.symm.toLinearMap.comp (T.comp e.toLinearMap),?_⟩
  rintro i ⟨t,x⟩ hx
  let u : Option (Fin (d i)) → K := fun j => j.elim t x
  have test := hT i (u (q i none),fun j => u (q i (some j))) (by
    rw [rearrange_combo]
    exact ⟨_,hx,rfl⟩)
  rw [rearrange_combo,rearrange_combo,rearrange_planes,← Submodule.map_sup] at test
  obtain ⟨w,hw,he⟩ := test
  have eq : frame dy i (t,x) - e.symm (T (e (frame y i (t,x)))) = w := by
    apply e.injective
    rw [map_sub,LinearEquiv.apply_symm_apply]
    exact he.symm
  exact eq.symm ▸ hw

omit [Fintype α] in
theorem inj_permute (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (h : ∀ i, Function.Injective (frame y i)) (i : ι) :
    Function.Injective (frame (rearrange y p q) i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨c,t⟩ hz
  let u := fun j => ((q i).symm j).elim c t
  have h' := rearrange_combo y p q i u
  have eq : (u (q i none),fun j => u (q i (some j))) = (c,t) := by simp [u]
  rw [eq,hz] at h'
  have eq' : (u none,fun j => u (some j)) = 0 :=
    h i (((Reindex.rows K p).injective (h'.symm.trans (map_zero _).symm)).trans (map_zero _).symm)
  have zero : u = 0 := by
    funext j
    cases j with
    | none => exact congrArg Prod.fst eq'
    | some j => exact congrFun (congrArg Prod.snd eq') j
  rw [← eq,zero]
  rfl

end Schubert.FrameArc
