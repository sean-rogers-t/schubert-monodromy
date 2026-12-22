module

public import Schubert.AnalyticPlaneSection
public import Schubert.AnalyticPlaneT2

@[expose] public section

/-! # The complex Grassmannian is Hausdorff -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {J V W T : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [TopologicalSpace T] {n : ℕ}

instance planeT2 : T2Space (Grassmannian ℂ V n) :=
  plane_t2 (fun P => local_columns (Fin (finrank ℂ V - n)) (by
    rw [Fintype.card_fin]
    have := GrassField.dimension P
    omega) P)

end Schubert.Analytic
