module

public import Schubert.TurnGraph
public import Schubert.WitnessScheme

@[expose] public section

/-!
# An actual marked family through a moving-frame point

All specializations of the ambient local ring are handled at once.
The marked line is the span of the normalized first combination of
the input frame. The construction does not assume the special fiber
of the projection to be finite.
-/

noncomputable section
namespace Schubert.Divisorial
open Module Global Descent FrameMap FrameInputs Intrinsic GrassIncidence Reindex

universe u
variable {α β ι R K : Type u} [CommRing R] [Field K]
    [Fintype α] [Fintype β] {a : ι → ℕ}

abbrev Data (K α β : Type u) [CommRing K] [Fintype α] [Fintype β]
    {ι : Type u} (a : ι → ℕ) := Total K α β (Model.inputRanks α β a)

/-- The marked choice is unique once its intersection is known to be a line. -/
structure AtFrame (T : Data K α β a) (z : SFrame K α β a) : Prop where
  full : ∀ i, Function.Injective (frame (forget z) i)
  solution : T.2.1.toSubmodule = graph z
  inputs : inputPoints (forget z) full = T.1

theorem AtFrame.unique {T T' : Data K α β a} {z : SFrame K α β a}
    (ht : AtFrame T z) (ht' : AtFrame T' z)
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z) : T = T' := by
  have eq {S : Data K α β a} (h : AtFrame S z) (i : ι) :
      (S.2.2 i).val.toSubmodule =
        (H z.1.1).toSubmodule ⊓ LinearMap.range (frameLin (forget z) i) := by
    apply Submodule.eq_of_le_of_finrank_le _ ((lines i).trans (line_dim dim _).symm).le
    have hi := (S.2.2 i).property
    have hs : S.2.1.toSubmodule = (H z.1.1).toSubmodule :=
      h.solution.trans (Witness.H_eq_graph z).symm
    have hp : (S.1 i).toSubmodule = LinearMap.range (frameLin (forget z) i) :=
      congrArg (fun B => (B i).toSubmodule) h.inputs.symm
    rw [← hs,← hp]
    exact hi
  exact total_ext (ht.inputs.symm.trans ht'.inputs)
    (Grassmannian.ext (ht.solution.trans ht'.solution.symm))
    (fun i => Grassmannian.ext ((eq ht i).trans (eq ht' i).symm))

theorem graph_family (hk : 0 < Fintype.card α)
    (ρ : R →+* K) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (w : SFrame R α β a)
    (hi : ∀ i, Function.Injective (frame (forget (sourceMap ρ w)) i)) :
    ∃ D : Data R α β a, ∀ (E : Type u) [Field E] (φ : R →+* E),
      AtFrame (mapTotal φ D) (sourceMap φ w) := by
  have hi' : ∀ i, Function.Injective (frame (targetMap ρ (forget w)) i) := by
    rwa [← forget_sourceMap]
  obtain ⟨B,hB⟩ := frame_planes ρ hu (forget w) hi'
  let v := fun i => frameLin (forget w) i (1,-w.1.2 i)
  have nonzero (i : ι) : mapAmbient ρ (v i) ≠ 0 := by
    have e : frame (targetMap ρ (forget w)) i (ρ 1,ρ ∘ (-w.1.2 i)) =
        mapAmbient ρ (v i) := frameLin_map ρ (forget w) i 1 (-w.1.2 i)
    rw [← e]
    intro hz
    have h := congrArg Prod.fst (hi' i (hz.trans (map_zero _).symm))
    exact one_ne_zero ((map_one ρ).symm.trans h)
  have ex (i : ι) : ∃ L : Line R α β, L.toSubmodule = Submodule.span R {v i} := by
    obtain ⟨L,hL⟩ := Parametric.columns_plane ρ hu (fun _ : Unit => v i)
      (n := Fintype.card α + Fintype.card β - 1)
      (by rw [Function.comp_def, Set.range_const,Fintype.card_unit]
          exact finrank_span_singleton (nonzero i)) (by rw [Fintype.card_unit])
    rw [Set.range_const] at hL
    exact ⟨L,hL⟩
  choose L hL using ex
  have le (i : ι) : (L i).toSubmodule ≤ (H w.1.1).toSubmodule ⊓ (B i).toSubmodule := by
    rw [hL,hB,Submodule.span_singleton_le_iff_mem]
    exact ⟨(mem_H _ _).mpr (incident_forget w i),⟨_,rfl⟩⟩
  let D : Data R α β a := ⟨B,H w.1.1,fun i => ⟨L i,le i⟩⟩
  refine ⟨D,fun E _ φ => ?_⟩
  have inj : ∀ i, Function.Injective (frame (forget (sourceMap φ w)) i) := by
    rw [forget_sourceMap]
    exact frame_lift_injective hk φ B (forget w) hB
  refine ⟨inj,?_,(map_inputFrame φ B (forget w) hB _ inj (forget_sourceMap φ w).symm).symm⟩
  exact (show (mapTotal φ D).2.1.toSubmodule = (H (sourceMap φ w).1.1).toSubmodule from
    extends_H φ w.1.1).trans (Witness.H_eq_graph _)

end Schubert.Divisorial
