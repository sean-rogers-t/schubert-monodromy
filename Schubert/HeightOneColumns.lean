module

public import Schubert.ReducedCoordinates

@[expose] public section

/-! # Lifting a prescribed frame, column by column

A family of planes over a local ring admits a frame lifting any chosen
frame of the residue planes. No coefficient field or canonical choice
of echelon form is needed.
-/

noncomputable section
namespace Schubert.Reindex
open Global FrameInputs FrameMap Descent Intrinsic

variable {R K α β ι : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}

theorem lift_prescribed_frame (ρ : R →+* K) (sur : Function.Surjective ρ)
    (D : Inputs R α β (Model.inputRanks α β a))
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i)) (e : mapInputs ρ D = inputPoints y inj) :
    ∃ F : Target R α β (fun i => Fintype.card β - a i),
      targetMap ρ F = y ∧ ∀ i, LinearMap.range (frameLin F i) ≤ (D i).toSubmodule := by
  let d := fun i => Fintype.card β - a i
  have ex (i : ι) (x : K × (Fin (d i) → K)) :
      ∃ v ∈ (D i).toSubmodule, mapAmbient ρ v = frame y i x := by
    apply Parametric.lift_vector ρ sur
    change _ ∈ (mapInputs ρ D i).toSubmodule
    rw [e]
    exact LinearMap.mem_range_self _ x
  choose v hv ev using fun i => ex i (1,0)
  choose w hw ew using fun i (j : Fin (d i)) => ex i (0,Pi.single j 1)
  let F : Target R α β d := (fun i => (v i).2, fun i => (v i).1,
    fun i => Matrix.of fun r j => (w i j).1 r,
    fun i => Matrix.of fun r j => (w i j).2 r)
  refine ⟨F,?_,?_⟩
  · have ev' (i : ι) : mapAmbient ρ (v i) = (y.2.1 i,y.1 i) := by
      simpa [frame_apply] using ev i
    have ew' (i : ι) (j : Fin (d i)) :
        mapAmbient ρ (w i j) = ((y.2.2.1 i).col j,(y.2.2.2 i).col j) := by
      simpa [frame_apply] using ew i j
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact funext fun i => congrArg Prod.snd (ev' i)
    · exact funext fun i => congrArg Prod.fst (ev' i)
    · exact funext fun i => Matrix.ext fun r j => congrFun (congrArg Prod.fst (ew' i j)) r
    · exact funext fun i => Matrix.ext fun r j => congrFun (congrArg Prod.snd (ew' i j)) r
  · intro i
    rintro _ ⟨⟨c,t⟩,rfl⟩
    have e₁ : frameLin F i (1,0) = v i := by simp [frameLin_apply,F]
    have e₂ (j : Fin (d i)) : frameLin F i (0,Pi.single j 1) = w i j := by
      apply Prod.ext <;> funext r <;> simp [frameLin_apply,F]
    have expand : (c,t) = c • (1,(0 : Fin (d i) → R)) +
        ∑ j, t j • ((0 : R),Pi.single j (1 : R)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext j
        simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    rw [expand,map_add,map_smul,e₁,map_sum]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hv i)) (Submodule.sum_mem _ ?_)
    intro j _
    rw [map_smul,e₂]
    exact Submodule.smul_mem _ _ (hw i j)

end Schubert.Reindex
