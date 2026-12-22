module

public import Schubert.FrameMap
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Incidence coordinates for moving frames

The first coefficient of the marked line is fixed to one. Its remaining
coefficients are `-l`. Incidence with the graph of `X` eliminates the lower
part of the first column. Subtracting the graph contribution from the other
columns recovers the moving frame parameters. These formulas are valid over
every commutative ring and commute with homomorphisms of rings.
-/

namespace Schubert.FrameMap
open Matrix

variable {R A α β ι : Type*} [CommRing R] [CommRing A] {d : ι → ℕ}

/-- The linear combination of a first column and the remaining frame columns. -/
def frameLin (y : Target R α β d) (i : ι) :
    (R × (Fin (d i) → R)) →ₗ[R] ((α → R) × (β → R)) where
  toFun u := (u.1 • y.2.1 i + y.2.2.1 i *ᵥ u.2, u.1 • y.1 i + y.2.2.2 i *ᵥ u.2)
  map_add' u v := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, add_smul, mulVec_add] <;> abel
  map_smul' c u := by
    apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_assoc, smul_add, mulVec_smul, RingHom.id_apply]

theorem frameLin_apply (y : Target R α β d) (i : ι) (c : R) (t : Fin (d i) → R) :
    frameLin y i (c, t) =
      (c • y.2.1 i + y.2.2.1 i *ᵥ t, c • y.1 i + y.2.2.2 i *ᵥ t) := rfl

variable [Fintype α]

/-- The marked combination of each input frame belongs to the graph. -/
def Incident (X : Matrix β α R) (l : ∀ i, Fin (d i) → R) (y : Target R α β d) : Prop :=
  ∀ i, (frameLin y i (1, -l i)).2 = X *ᵥ (frameLin y i (1, -l i)).1

/-- Solve incidence for the lower part of the first column. -/
theorem incident_iff (X : Matrix β α R) (l : ∀ i, Fin (d i) → R) (y : Target R α β d) :
    Incident X l y ↔ ∀ i, y.1 i = X *ᵥ y.2.1 i + (y.2.2.2 i - X * y.2.2.1 i) *ᵥ l i := by
  apply forall_congr'
  intro i
  simp only [frameLin_apply, one_smul, mulVec_neg, ← sub_eq_add_neg, mulVec_sub,
    mulVec_mulVec, sub_mulVec, sub_eq_iff_eq_add]
  apply iff_of_eq
  congr 1
  abel

theorem incident_forget (z : Source R α β d) : Incident z.1.1 z.1.2 (forget z) := by
  rw [incident_iff]
  intro i
  simp only [forget, add_sub_cancel_left]

/-- The incidence equations with a marked line in each frame. -/
abbrev Incidence (R α β : Type*) [CommRing R] [Fintype α] {ι : Type*} (d : ι → ℕ) :=
  {p : (Matrix β α R × (∀ i, Fin (d i) → R)) × Target R α β d //
    Incident p.1.1 p.1.2 p.2}

/-- The moving parameters give coordinates on the marked incidence locus. -/
def incidenceEquiv : Source R α β d ≃ Incidence R α β d where
  toFun z := ⟨(z.1, forget z), incident_forget z⟩
  invFun p := (p.val.1,
    (fun i => p.val.2.2.1 i - p.val.2.2.2.1 i *ᵥ p.val.1.2 i),
    p.val.2.2.2.1, fun i => p.val.2.2.2.2 i - p.val.1.1 * p.val.2.2.2.1 i)
  left_inv z := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext i
      simp only [forget, w0, add_sub_cancel_right]
    · funext i
      simp only [forget, add_sub_cancel_left]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
    · funext i
      simp only [forget, w0, sub_add_cancel]
      exact ((incident_iff _ _ _).mp p.property i).symm
    · funext i
      simp only [forget, w0, sub_add_cancel]
    · funext i
      simp only [forget, add_sub_cancel]

@[simp] theorem incidenceEquiv_apply (z : Source R α β d) :
    (incidenceEquiv z).val = (z.1, forget z) := rfl

@[simp] theorem incidenceEquiv_graph (z : Source R α β d) :
    (incidenceEquiv z).val.1.1 = z.1.1 := rfl

@[simp] theorem incidenceEquiv_marks (z : Source R α β d) :
    (incidenceEquiv z).val.1.2 = z.1.2 := rfl

@[simp] theorem incidenceEquiv_target (z : Source R α β d) :
    (incidenceEquiv z).val.2 = forget z := rfl

theorem incidenceEquiv_symm_apply (p : Incidence R α β d) :
    incidenceEquiv.symm p = (p.val.1,
      (fun i => p.val.2.2.1 i - p.val.2.2.2.1 i *ᵥ p.val.1.2 i),
      p.val.2.2.2.1, fun i => p.val.2.2.2.2 i - p.val.1.1 * p.val.2.2.2.1 i) := rfl

@[simp] theorem forget_incidenceEquiv_symm (p : Incidence R α β d) :
    forget (incidenceEquiv.symm p) = p.val.2 :=
  congrArg (fun q => q.val.2) (incidenceEquiv.apply_symm_apply p)

section ChangeRing
variable (φ : R →+* A)

/-- Specialize every moving parameter along a ring homomorphism. -/
def sourceMap (z : Source R α β d) : Source A α β d :=
  ((z.1.1.map φ, fun i => φ ∘ z.1.2 i), (fun i => φ ∘ z.2.1 i),
    (fun i => (z.2.2.1 i).map φ), fun i => (z.2.2.2 i).map φ)

/-- Specialize all columns of every target frame. -/
def targetMap (y : Target R α β d) : Target A α β d :=
  ((fun i => φ ∘ y.1 i), (fun i => φ ∘ y.2.1 i),
    (fun i => (y.2.2.1 i).map φ), fun i => (y.2.2.2 i).map φ)

omit [Fintype α] in
theorem frameLin_map (y : Target R α β d) (i : ι) (c : R) (t : Fin (d i) → R) :
    frameLin (targetMap φ y) i (φ c, φ ∘ t) =
      (φ ∘ (frameLin y i (c, t)).1, φ ∘ (frameLin y i (c, t)).2) := by
  apply Prod.ext <;> funext j <;>
    simp only [frameLin_apply, targetMap, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, φ.map_mulVec]

theorem Incident.map {X : Matrix β α R} {l : ∀ i, Fin (d i) → R} {y : Target R α β d}
    (h : Incident X l y) : Incident (X.map φ) (fun i => φ ∘ l i) (targetMap φ y) := by
  intro i
  have hm := frameLin_map φ y i 1 (-l i)
  rw [map_one, show φ ∘ (-l i) = -(φ ∘ l i) by funext j; exact map_neg φ _] at hm
  rw [hm]
  funext j
  exact (congrArg φ (congrFun (h i) j)).trans (φ.map_mulVec _ _ j)

/-- Base change of a graph, its marks and all the incident frames. -/
def incidenceMap (p : Incidence R α β d) : Incidence A α β d :=
  ⟨((p.val.1.1.map φ, fun i => φ ∘ p.val.1.2 i), targetMap φ p.val.2), p.property.map φ⟩

theorem forget_sourceMap (z : Source R α β d) :
    forget (sourceMap φ z) = targetMap φ (forget z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i r
    simp only [sourceMap, targetMap, forget, w0, Pi.add_apply, Function.comp_apply, mulVec,
      dotProduct, map_apply, map_add, map_sum, map_mul]
  · funext i r
    simp only [sourceMap, targetMap, forget, w0, Pi.add_apply, Function.comp_apply,
      map_add, φ.map_mulVec]
  · funext i
    simp only [sourceMap, targetMap, forget, Matrix.map_mul, Matrix.map_add φ (map_add φ)]

theorem incidenceEquiv_map (z : Source R α β d) :
    incidenceEquiv (sourceMap φ z) = incidenceMap φ (incidenceEquiv z) := by
  apply Subtype.ext
  exact Prod.ext rfl (forget_sourceMap φ z)

theorem incidenceEquiv_symm_map (p : Incidence R α β d) :
    incidenceEquiv.symm (incidenceMap φ p) = sourceMap φ (incidenceEquiv.symm p) := by
  apply incidenceEquiv.injective
  rw [Equiv.apply_symm_apply, incidenceEquiv_map, Equiv.apply_symm_apply]

end ChangeRing

end Schubert.FrameMap
