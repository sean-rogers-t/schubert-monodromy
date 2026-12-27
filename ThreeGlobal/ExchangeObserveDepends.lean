module

public import ThreeGlobal.ExchangeObserveRefresh

/-!
# Universal coefficient comparisons on infinitesimally rigid marks
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

variable {w : Bool}

/-- Equality at the retained slots means that the two families differ
by a permitted perturbation. -/
theorem window_between {r : VectorZ ι n} (g : Chart K a r) {x y : g.Slot → L}
    (hs : ∀ v, (g.gauge v).plane (g.gr x v) = I v)
    (same : ∀ i ∉ g.discard w, x i = y i) :
    if w then Window I ⊤ (g.outer y - g.outer x)
    else Window ⊥ I (g.outer y - g.outer x) := by
  have gr : g.gr y = g.gr x :=
    funext fun v => Matrix.ext fun i j =>
      (same _ (fun h => h.1 ⟨v,i,j⟩ rfl)).symm
  have eq : g.family y w = g.family x w :=
    funext fun b => Matrix.ext fun i j =>
      (same _ (fun h => h.2 ⟨b,i,j⟩ rfl)).symm
  cases w
  · refine ⟨fun b t ht => ?_,fun b t => ?_⟩
    · rw [show t = 0 from ht,mulVec_zero]
    have pr : g.project y = g.project x := by unfold Chart.project; rw [gr]
    have v := g.project_move y b
    rw [eq,pr,← g.project_move] at v
    rw [← hs,← g.project_kernel,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,
      Pi.sub_apply,Matrix.mul_sub,v,sub_self,Matrix.zero_mulVec]
  refine ⟨fun b t ht => ?_,fun _ _ => Submodule.mem_top⟩
  have inc : g.incl y = g.incl x := by unfold Chart.incl; rw [gr]
  have v := g.incl_move y b
  rw [eq,inc,← g.incl_move] at v
  rw [← hs,← g.incl_range] at ht
  obtain ⟨u,rfl⟩ := ht
  rw [mulVecLin_apply,mulVec_mulVec,Pi.sub_apply,Matrix.sub_mul,v,sub_self,Matrix.zero_mulVec]

/-- It is enough to know the minors for a single free mark and all
permitted variations there. The resulting statement applies over
every field extension, also at special families and zero values. -/
theorem depends_of_free [Infinite K] [Infinite L] (free : FreeMark K M I)
    (keep : keeps M I)
    (agree : ∀ W, (if w then Window I ⊤ W else Window ⊥ I W) →
      Minors (plug K e (values M) p) (plug K e (values (M+W)) p)) :
    Depends e w p (ranks I) := by
  apply Depends.of_mark keep
  intro g x hm hs E _ _ u v same i j
  rw [g.coeff_outer,g.coeff_outer,g.coeff_outer,g.coeff_outer]
  refine compare_companions (free g x hm hs) (g.discard w) _ _ ?_ same
  intro y fixed
  have t := agree _ (window_between g hs fixed) i j
  rw [← hm,add_sub_cancel] at t
  rwa [g.coeff_outer,g.coeff_outer,g.coeff_outer,g.coeff_outer] at t

theorem Fixed.depends [Infinite K] [Infinite L] [Fintype ι]
    (f : Fixed M I) (gen : AlgebraicIndependent K (values M))
    (keep : keeps M I)
    (agree : ∀ W, (if w then Window I ⊤ W else Window ⊥ I W) →
      Minors (plug K e (values M) p) (plug K e (values (M+W)) p)) :
    Depends e w p (ranks I) :=
  depends_of_free (f.free gen) keep agree

end ThreePlane.Exchange.Obstruction
