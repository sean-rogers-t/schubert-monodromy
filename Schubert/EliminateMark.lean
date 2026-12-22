module

public import Schubert.IncidenceCoordinates
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Eliminating the marked line in a graph chart

After projection modulo the graph, suppose the remaining columns in each
frame have a linear left inverse. Every unimodular coefficient vector
mapping into the graph then has a unit first coefficient. Normalization
therefore recovers the unique mark over any commutative ring.

Over a field a marked line intersection with an injective frame suffices
for this left inverse to exist.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix

variable {R α β ι : Type*} [CommRing R] [Fintype α] {d : ι → ℕ}
  (X : Matrix β α R) (y : Target R α β d)

/-- Remaining columns of the frame projected along the graph of `X`. -/
def tail (i : ι) : (Fin (d i) → R) →ₗ[R] (β → R) :=
  (y.2.2.2 i - X * y.2.2.1 i).mulVecLin

/-- Each projected tail is a split injection. -/
def OpenTail : Prop :=
  ∀ i, ∃ L : (β → R) →ₗ[R] (Fin (d i) → R), Function.LeftInverse L (tail X y i)

/-- Each frame maps a unimodular coefficient vector into the graph. -/
def MeetsChart : Prop :=
  ∀ i, ∃ c : R × (Fin (d i) → R),
    (∃ g : (R × (Fin (d i) → R)) →ₗ[R] R, g c = 1) ∧
    (frameLin y i c).2 = X *ᵥ (frameLin y i c).1

theorem frameLin_on_graph_iff (i : ι) (c : R) (t : Fin (d i) → R) :
    (frameLin y i (c, t)).2 = X *ᵥ (frameLin y i (c, t)).1 ↔
      tail X y i t = c • (X *ᵥ y.2.1 i - y.1 i) := by
  simp only [frameLin_apply, mulVec_add, mulVec_smul, mulVec_mulVec, tail,
    mulVecLin_apply, sub_mulVec, smul_sub, sub_eq_sub_iff_add_eq_add]
  rw [add_comm (c • y.1 i)]

theorem Incident.meetsChart {X : Matrix β α R} {l : ∀ i, Fin (d i) → R}
    {y : Target R α β d} (inc : Incident X l y) : MeetsChart X y :=
  fun i ↦ ⟨(1, -l i), ⟨LinearMap.fst R _ _, rfl⟩, inc i⟩

/-- A left inverse recovers the tail coefficients, and unimodularity
forces the first coefficient to be a unit. -/
theorem first_isUnit (i : ι) (L : (β → R) →ₗ[R] (Fin (d i) → R))
    (hL : Function.LeftInverse L (tail X y i)) (c : R) (t : Fin (d i) → R)
    (unimod : ∃ g : (R × (Fin (d i) → R)) →ₗ[R] R, g (c, t) = 1)
    (meets : (frameLin y i (c, t)).2 = X *ᵥ (frameLin y i (c, t)).1) :
    IsUnit c ∧ t = c • L (X *ᵥ y.2.1 i - y.1 i) := by
  have ht := congrArg L ((frameLin_on_graph_iff X y i c t).mp meets)
  rw [hL t, map_smul] at ht
  refine ⟨?_, ht⟩
  obtain ⟨g, hg⟩ := unimod
  apply IsUnit.of_mul_eq_one (g (1, L (X *ᵥ y.2.1 i - y.1 i)))
  rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, ← ht, hg]

theorem OpenTail.mark_unique {X : Matrix β α R} {y : Target R α β d}
    (h : OpenTail X y) {l m : ∀ i, Fin (d i) → R}
    (hl : Incident X l y) (hm : Incident X m y) : l = m := by
  funext i
  obtain ⟨L, hL⟩ := h i
  apply hL.injective
  exact add_left_cancel (((incident_iff X l y).mp hl i).symm.trans
    ((incident_iff X m y).mp hm i))

/-- On the split-injection locus, incidence without a chosen mark
determines a unique normalized coefficient vector in every frame. -/
theorem existsUnique_mark (h : OpenTail X y) (meets : MeetsChart X y) :
    ∃! l, Incident X l y := by
  let L := fun i ↦ (h i).choose
  let l := fun i ↦ -L i (X *ᵥ y.2.1 i - y.1 i)
  have inc : Incident X l y := by
    intro i
    obtain ⟨⟨c, t⟩, unimod, hi⟩ := meets i
    obtain ⟨hu, ht⟩ := first_isUnit X y i (L i) (h i).choose_spec c t unimod hi
    rw [frameLin_on_graph_iff, one_smul]
    apply hu.smul_left_cancel.mp
    rw [← map_smul, show -l i = L i (X *ᵥ y.2.1 i - y.1 i) from neg_neg _, ← ht]
    exact (frameLin_on_graph_iff X y i c t).mp hi
  exact ⟨l, inc, fun _ hm ↦ h.mark_unique hm inc⟩

section Field
variable {K : Type*} [Field K] {X : Matrix β α K} {l : ∀ i, Fin (d i) → K}
  {y : Target K α β d}

/-- In a frame with a normalized mark, an intersection of dimension one
excludes any nonzero tail vector in the graph. -/
theorem Incident.openTail (inc : Incident X l y)
    (inj : ∀ i, Function.Injective (frameLin y i))
    (lines : ∀ i, Module.finrank K
      (X.mulVecLin.graph ⊓ LinearMap.range (frameLin y i) : Submodule K _) = 1) :
    OpenTail X y := by
  intro i
  have hk : LinearMap.ker (tail X y i) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    let H := X.mulVecLin.graph ⊓ LinearMap.range (frameLin y i)
    have mark : frameLin y i (1, -l i) ∈ H := ⟨inc i, ⟨_, rfl⟩⟩
    have nz : frameLin y i (1, -l i) ≠ 0 := by
      intro hz
      exact one_ne_zero (congrArg Prod.fst (inj i (hz.trans (map_zero _).symm)))
    have mem : frameLin y i (0, t) ∈ H := by
      refine ⟨?_, ⟨_, rfl⟩⟩
      apply (frameLin_on_graph_iff X y i 0 t).mpr
      rw [zero_smul, ht]
    have line : H = Submodule.span K {frameLin y i (1, -l i)} :=
      eq_span_singleton_of_mem_of_finrank_eq_one (lines i) mark nz
    rw [line] at mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    rw [← map_smul] at hc
    have eq := inj i hc
    have first : c * 1 = (0 : K) := congrArg Prod.fst eq
    rw [mul_one] at first
    rw [first, zero_smul] at eq
    exact (congrArg Prod.snd eq).symm
  obtain ⟨L, hL⟩ := (tail X y i).exists_leftInverse_of_injective hk
  exact ⟨L, fun t ↦ LinearMap.congr_fun hL t⟩

end Field
end Schubert.FrameMap
