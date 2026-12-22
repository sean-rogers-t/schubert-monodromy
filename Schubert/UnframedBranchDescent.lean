module

public import Schubert.UnframedBranchPlanes
public import Schubert.UnframedBranchFixed

@[expose] public section

/-!
# Descent to the field of the input planes

For a surviving ramification component, the intrinsic uniqueness theorem
recovers the solution graph after any field embedding. Two embeddings
carrying the same ordered inputs must therefore agree on the normalized
tuple. This is field descent, not cancellation of a rational factor from
a stably rational field.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}

variable {z w : SFrame K α β a} {p : ι → α} {q : Pivots β a}


open FrameInputs Global

theorem entries_sourceMap (f : K →+* E) (w : SFrame K α β a) (l : SrcIdx α β a) :
    entries (sourceMap f w) l = f (entries w l) := by
  rcases l with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

theorem canonical_map_iff (f : K →+* E) :
    Canonical (sourceMap f w) p q ↔ Canonical w p q := by
  have refl (x : K) : f x = 0 ↔ x = 0 := map_eq_zero_iff f f.injective
  have t : block (sourceMap f w) q = fun i => (block w q i).map f := rfl
  have zer : (sourceMap f w).1.2 = 0 ↔ w.1.2 = 0 := by
    simp only [sourceMap,funext_iff,Pi.zero_apply,Function.comp_apply,refl]
  have mark (i) : (sourceMap f w).2.1 i (p i) = 1 ↔ w.2.1 i (p i) = 1 := by
    change f _ = 1 ↔ _
    exact (f.injective.eq_iff' (map_one f))
  have tail (i) : block (sourceMap f w) q i = 1 ↔ block w q i = 1 := by
    rw [t]
    constructor
    · intro h
      apply Matrix.ext
      intro r j
      have eq := congrFun (congrFun h r) j
      apply f.injective
      simpa [Matrix.one_apply] using eq
    · intro h
      simp [h]
  have lift (i) : (sourceMap f w).2.2.1 i (p i) = 0 ↔ w.2.2.1 i (p i) = 0 := by
    simp only [sourceMap,funext_iff,Pi.zero_apply,Matrix.map_apply,refl]
  constructor
  · intro c
    exact ⟨zer.mp c.zero,fun i => (mark i).mp (c.mark i),fun i => (tail i).mp (c.tail i),
      fun i => (lift i).mp (c.lift i)⟩
  · intro c
    exact ⟨zer.mpr c.zero,fun i => (mark i).mpr (c.mark i),fun i => (tail i).mpr (c.tail i),
      fun i => (lift i).mpr (c.lift i)⟩

variable [Fintype α]

theorem Canonical.inj (c : Canonical w p q) (i : ι) :
    Function.Injective (frame (forget w) i) :=
  Function.LeftInverse.injective (g:=read w.1.1 p q i) (c.read_frame i)

theorem mapped_input (f : K →+* E) (z : SFrame K α β a)
    (inj : ∀ i, Function.Injective (frame (forget z) i)) :
    underlying (mapInputs f (inputPoints (forget z) inj)) =
      planes (forget (sourceMap f z)) := by
  let _ := f.toAlgebra
  rw [forget_sourceMap]
  exact input_extension (E:=E) _ inj

variable [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] [CharZero K]
  {e : (ι × β) ≃ Out α β ι a}

theorem image_critical (h : Survives k e z) (f : K →+* E) :
    ¬ Regular (graph (sourceMap f z)) (planes (forget (sourceMap f z))) := by
  let _ := f.toAlgebra
  change ¬ Regular (graph (mapSource E z)) (planes (forget (mapSource E z)))
  rw [← GrassField.surjective_iff,intrinsic_iff _ (extended_marks h) (extended_inj h)]
  obtain ⟨_,_,_,_,y,ne,_,hl⟩ := h.local_data
  exact ramified_map e z y ne hl

theorem graph_equal (h : Survives k e z) (f g : K →+* E)
    (same : planes (forget (sourceMap f z)) = planes (forget (sourceMap g z))) :
    graph (sourceMap f z) = graph (sourceMap g z) := by
  let _ := g.toAlgebra
  apply unique_plane h
  · rw [graph,LinearMap.finrank_range_of_inj (ChartInputs.inc_injective _),finrank_pi]
  · rw [← map_forget]
    have c := image_critical h f
    rw [same] at c
    exact c

/-- Input subspaces alone detect equality of all normalized entries,
even under embeddings of a larger transcendental field. -/
theorem Gauge.equal_after (G : Gauge z w p q) (h : Survives k e z) (f g : K →+* E)
    (same : mapInputs f (inputPoints (forget z) (frame_inj _ h.marks (tail_inj h))) =
      mapInputs g (inputPoints (forget z) (frame_inj _ h.marks (tail_inj h)))) :
    sourceMap f w = sourceMap g w := by
  have hp := congrArg underlying same
  rw [mapped_input,mapped_input] at hp
  have hg := graph_equal h f g hp
  have same_graph (φ : K →+* E) : Intrinsic.graph (sourceMap φ z) = Intrinsic.graph (sourceMap φ w) := by
    simp only [Intrinsic.graph,sourceMap,G.graph]
  rw [same_graph,same_graph] at hg
  have eq : inputPoints (forget z) (frame_inj _ h.marks (tail_inj h)) =
      inputPoints (forget w) G.toCanonical.inj :=
    funext fun i => Grassmannian.ext (congrFun G.same_planes i)
  rw [eq] at same
  have hp' := congrArg underlying same
  rw [mapped_input,mapped_input] at hp'
  exact ((canonical_map_iff f).mpr G.toCanonical).unique
    ((canonical_map_iff g).mpr G.toCanonical) hg hp'

end Schubert.BranchChart
