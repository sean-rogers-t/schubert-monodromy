module

public import Schubert.StaircaseProject
public import Schubert.StaircaseScale
public import Schubert.GenericRegular
public import Schubert.AnalyticCount
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The projective rank problem has the generic sheet count

Outside a countable set of complex parameters all scaled target frames
are still independent. Taking the span of scaled columns gives the
actual solution plane. Every solution occurs once modulo independent
nonzero column scalings.
-/

noncomputable section
namespace Schubert.Staircase
open Module FrameMap Intrinsic

variable {k m s : ℕ} {a : Fin s → ℕ}

theorem scaled_rank (t : ℂ) (X : Arr k m s) :
    finrank ℂ (Submodule.span ℂ (Set.range (columns (toAmbient k m t) X))) =
      finrank ℂ (Submodule.span ℂ (Set.range (sX t X))) := by
  have eq : columns (toAmbient k m t) X =
      (flatten k m).symm.toLinearMap ∘ sX t X := rfl
  rw [eq,Set.range_comp,← Submodule.map_span,LinearEquiv.finrank_map_eq]

variable (hk : 0 < Fintype.card (Fin k)) (hm : 0 < Fintype.card (Fin m))
    (cap : ∀ i, a i ≤ Fintype.card (Fin m))
    (total : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m))

include hk hm cap total

theorem solution_map (y : Data k m a) {t : ℂ} (ht : t ≠ 0)
    (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) (rescale (a:=a) t y))) :
    ∃ f : Admissible (fixed y) t → Solutions (Fintype.card (Fin k))
      (planes (rescale (a:=a) t y)), Function.Surjective f ∧
      (∀ X Y, f X = f Y ↔ ColumnEq X.val Y.val) ∧
      (∀ X, (f X).val = Submodule.span ℂ (Set.range (columns (toAmbient k m t) X.val))) ∧
      (∀ X : Admissible (fixed y) t,
        finrank ℂ (Submodule.span ℂ (Set.range (sX t X.val))) = k) := by
  let P := planes (rescale (a:=a) t y)
  let A := toAmbient (s:=s) k m t
  have inj (i) : Function.Injective (A i) :=
    (flatten k m).symm.injective.comp (scale_injective ht i)
  have image (i) : (fixed y i).map (A i) = P i := map_fixed (a:=a) y t i
  have ambient : finrank ℂ (Ambient ℂ (Fin k) (Fin m)) =
      Fintype.card (Fin k) + Fintype.card (Fin m) := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (i) : finrank ℂ (P i) + a i = Fintype.card (Fin m) + 1 := by
    unfold P
    rw [planes,
      LinearMap.finrank_range_of_inj (generic_frame_injective hk _ hy i),
      finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    have := cap i
    omega
  have reg (H : Solutions (Fintype.card (Fin k)) P) : Regular H.val P :=
    (generic_regular hk hm cap total _ hy H).1
  let e : Admissible (fixed y) t ≃ Tuples (fixed y) A (Fintype.card (Fin k)) :=
    Equiv.subtypeEquiv (Equiv.refl _) fun X => by
      have he := scaled_rank (k:=k) (m:=m) t X
      exact ⟨fun h => ⟨h.1,h.2.1,he.le.trans (le_trans h.2.2 (Fintype.card_fin k).ge)⟩,
        fun h => ⟨h.1,h.2.1,he.ge.trans (le_trans h.2.2 (Fintype.card_fin k).le)⟩⟩
  let f := space (fixed y) P A inj image hm ambient rank total reg
  refine ⟨f ∘ e,(space_surjective _ _ _ inj image hm ambient rank total reg).comp e.surjective,
    fun X Y => space_eq_iff _ _ _ inj image hm ambient rank total reg (e X) (e Y),
    fun _ => rfl,fun X => ?_⟩
  rw [← scaled_rank]
  exact (f (e X)).property.1.trans (Fintype.card_fin _)

theorem count_tuple (y : Data k m a) (hy : AlgebraicIndependent ℚ (tEquiv (a:=a) y)) :
    ∃ bad : Set ℂ, bad.Countable ∧ ∀ t ∉ bad,
      ∃ (S : Type) (_ : Finite S) (f : Admissible (fixed y) t → S),
        Nat.card S = Divisorial.sheetCount ℚ (Fin k) (Fin m) a hk ∧
        Function.Surjective f ∧ (∀ X Y, f X = f Y ↔ ColumnEq X.val Y.val) := by
  refine ⟨_,(dependent_countable y hy).insert 0,fun t h => ?_⟩
  have ht : t ≠ 0 := fun eq => h (Or.inl eq)
  have ht' : AlgebraicIndependent ℚ (tEquiv (a:=a) (rescale (a:=a) t y)) :=
    Classical.byContradiction fun n => h (Or.inr n)
  obtain ⟨f,surj,eq,-⟩ := solution_map hk hm cap total y ht ht'
  obtain ⟨fin,card⟩ := Analytic.count_planes hk hm cap total ℚ _ ht'
  exact ⟨_,fin,f,card,surj,eq⟩

end Schubert.Staircase
