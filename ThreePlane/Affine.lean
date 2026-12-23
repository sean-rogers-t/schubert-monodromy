module

public import ThreePlane.Chart
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
An explicit polynomial chart for an ordinary Schubert fiber.
Choose a retraction p onto H. A plane in the graph open is represented
by its unique lift s : H → V satisfying p ∘ s = id. The quotient below
has one variable for each entry of s, its normalizing linear relations
and the projected rank minors. All minors are imposed before reduction.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module MvPolynomial

variable {L V I J A : Type*} [Field L] [AddCommGroup V] [Module L V]
  [CommRing A] [Algebra L A] {H : Submodule L V}

/-- The value of a row on a column of the universal matrix. -/
def coords (b : Basis I L (Dual L V)) (c : Basis J L H) :
    Dual L V →ₗ[L] H →ₗ[L] MvPolynomial (I × J) L :=
  b.constr L fun i => c.constr L fun j => X (i,j)

variable (b : Basis I L (Dual L V)) (c : Basis J L H)

@[simp]
theorem coords_basis (i j) : coords b c (b i) (c j) = X (i,j) := by
  simp [coords]

/-- Applying an algebra homomorphism to every entry gives a bilinear array. -/
def specialize (f : MvPolynomial (I × J) L →ₐ[L] A) : Dual L V →ₗ[L] H →ₗ[L] A :=
  (f.toLinearMap.compRight L).comp (coords b c)

theorem specialize_apply (f : MvPolynomial (I × J) L →ₐ[L] A) (φ x) :
    specialize b c f φ x = f (coords b c φ x) := rfl

def evaluate (M : Dual L V →ₗ[L] H →ₗ[L] A) : MvPolynomial (I × J) L →ₐ[L] A :=
  aeval fun p => M (b p.1) (c p.2)

theorem specialize_evaluate (M : Dual L V →ₗ[L] H →ₗ[L] A) :
    specialize b c (evaluate b c M) = M := by
  apply b.ext
  intro i
  apply c.ext
  intro j
  rw [specialize_apply, coords_basis, evaluate, aeval_X]

theorem evaluate_coords (M : Dual L V →ₗ[L] H →ₗ[L] A) (φ x) :
    evaluate b c M (coords b c φ x) = M φ x := by
  rw [← specialize_apply, specialize_evaluate]

theorem specialized_generate (f : MvPolynomial (I × J) L →ₐ[L] A) (hf : Function.Surjective f) :
    Algebra.adjoin L (Set.range fun p : Dual L V × H => specialize b c f p.1 p.2) = ⊤ := by
  let R := Algebra.adjoin L (Set.range fun p : Dual L V × H => specialize b c f p.1 p.2)
  have hv (i : I × J) : f (X i) ∈ R := by
    apply Algebra.subset_adjoin
    exact ⟨(b i.1,c i.2), by simp [specialize_apply]⟩
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨q, rfl⟩ := hf x
  change f q ∈ R
  induction q using MvPolynomial.induction_on with
  | C t =>
    rw [← MvPolynomial.algebraMap_eq, f.commutes]
    exact R.algebraMap_mem _
  | add p q ih jh =>
    rw [map_add]
    exact R.add_mem ih jh
  | mul_X p i ih =>
    rw [map_mul]
    exact R.mul_mem ih (hv i)

variable {τ : Type*} (p : End L V) (U : τ → Submodule L V) (r : τ → ℕ)

/-- Normalization and determinantal equations on a bilinear array. -/
def Relations (M : Dual L V →ₗ[L] H →ₗ[L] A) : Prop :=
  (∀ (φ : Dual L V) (x : H), M (φ.comp p) x = algebraMap L A (φ x)) ∧
  ∀ i (φ : Fin (r i+1) → Dual L V), (∀ l, φ l ∈ (U i).dualAnnihilator) →
    ∀ x : Fin (r i+1) → H, (Matrix.of fun l j => M (φ l) (x j)).det = 0

/-- The defining polynomials, with no radical or saturation. -/
def generators : Set (MvPolynomial (I × J) L) :=
  Set.range (fun t : Dual L V × H =>
    coords b c (t.1.comp p) t.2 - C (t.1 t.2)) ∪
  {z | ∃ i, ∃ φ : Fin (r i+1) → Dual L V, (∀ l, φ l ∈ (U i).dualAnnihilator) ∧
       ∃ x : Fin (r i+1) → H, z = (Matrix.of fun l j => coords b c (φ l) (x j)).det}

def ideal : Ideal (MvPolynomial (I × J) L) := Ideal.span (generators b c p U r)


theorem respects_iff (f : MvPolynomial (I × J) L →ₐ[L] A) :
    (∀ z ∈ ideal b c p U r, f z = 0) ↔ Relations p U r (specialize b c f) := by
  have hdet (i) (φ : Fin (r i+1) → Dual L V) (x : Fin (r i+1) → H) :
      f (Matrix.of fun l j => coords b c (φ l) (x j)).det =
        (Matrix.of fun l j => specialize b c f (φ l) (x j)).det :=
    f.map_det _
  have hnorm (φ : Dual L V) (x : H) :
      f (coords b c (φ.comp p) x - C (φ x)) =
        specialize b c f (φ.comp p) x - algebraMap L A (φ x) := by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, f.commutes, specialize_apply]
  change ideal b c p U r ≤ RingHom.ker f.toRingHom ↔ _
  rw [ideal, Ideal.span_le]
  constructor
  · intro hf
    constructor
    · intro φ x
      rw [← sub_eq_zero, ← hnorm]
      exact hf (Or.inl ⟨(φ,x),rfl⟩)
    intro i φ hφ x
    rw [← hdet]
    exact hf (Or.inr ⟨i,φ,hφ,x,rfl⟩)
  · rintro ⟨hn, hd⟩ z (⟨⟨φ,x⟩, rfl⟩ | ⟨i,φ,hφ,x,rfl⟩)
    · exact (hnorm φ x).trans (sub_eq_zero.mpr (hn φ x))
    exact (hdet i φ x).trans (hd i φ hφ x)

/-- The unreduced affine coordinate ring. -/
abbrev RingOf := MvPolynomial (I × J) L ⧸ ideal b c p U r

def universal : Dual L V →ₗ[L] H →ₗ[L] RingOf b c p U r :=
  specialize b c (Ideal.Quotient.mkₐ L _)

theorem universal_relations : Relations p U r (universal b c p U r) :=
  (respects_iff b c p U r _).mp fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx

def descend {M : Dual L V →ₗ[L] H →ₗ[L] A} (h : Relations p U r M) :
    RingOf b c p U r →ₐ[L] A :=
  Ideal.Quotient.liftₐ _ (evaluate b c M) ((respects_iff b c p U r _).mpr
    (by rwa [specialize_evaluate]))

theorem descend_apply {M : Dual L V →ₗ[L] H →ₗ[L] A}
    (h : Relations p U r M) (φ x) :
    descend b c p U r h (universal b c p U r φ x) = M φ x :=
  evaluate_coords b c M φ x

end ThreePlane.Affine
