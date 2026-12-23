module

public import ThreePlane.MinorLift
public import Mathlib.Algebra.DualNumber

/-!
# First-order Schubert minors

The linearized condition on the kernel forces every forbidden determinant
to vanish over the dual numbers. The rows and columns can be arbitrary
elements of the two specified spaces.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module DualNumber

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
  {H P : Submodule F V} {n j : ℕ}

/-- Entries of the map `v ↦ v + ε T v`, tested against the given covectors. -/
def firstMinorMatrix (T : End F V) (φ : I → Dual F V) (x : J → V) :
    Matrix I J (DualNumber F) :=
  Matrix.of fun i l ↦ (⟨φ i (x l), φ i (T (x l))⟩ : DualNumber F)

variable [FiniteDimensional F V] {φ : Fin n → Dual F V} {x : Fin n → V}

/-- More columns than the dimension of the image of `H` in `V/P` give a
nonzero coefficient tuple whose combination belongs to `H ∩ P`. -/
private theorem column_relation (hr : finrank F (H.map P.mkQ) < n)
    (hx : ∀ i, x i ∈ H) :
    ∃ (c : Fin n → F) (l : Fin n), c l ≠ 0 ∧ (∑ i, c i • x i) ∈ H ⊓ P := by
  let S := H.map P.mkQ
  let y : Fin n → S := fun i ↦ ⟨P.mkQ (x i), Submodule.mem_map.mpr ⟨_, hx i, rfl⟩⟩
  have hdep : ¬ LinearIndependent F y := by
    intro hi
    have hle := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact hr.not_ge hle
  obtain ⟨c, hc, l, hl⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, l, hl, H.sum_mem (fun i _ ↦ H.smul_mem _ (hx i)), ?_⟩
  have h := congrArg S.subtype hc
  rw [map_sum, map_zero] at h
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQ (∑ i, c i • x i) = 0
  rw [map_sum]
  simpa only [map_smul, y, Submodule.subtype_apply] using h

/-- The ordinary constant determinant is zero as soon as the size exceeds
the projection rank. -/
theorem constant_minor_eq_zero (hr : finrank F (H.map P.mkQ) < n)
    (hφ : ∀ i, φ i ∈ P.dualAnnihilator) (hx : ∀ i, x i ∈ H) :
    (Matrix.of fun i l ↦ φ i (x l)).det = 0 := by
  obtain ⟨c, l, hl, hv⟩ := column_relation hr hx
  let M := Matrix.of fun i l ↦ φ i (x l)
  have hs : c l * M.det = 0 := by
    rw [← smul_eq_mul, ← Matrix.det_updateCol_sum M l c]
    apply Matrix.det_eq_zero_of_column_eq_zero l
    intro i
    rw [Matrix.updateCol_self]
    have hz := (Submodule.mem_dualAnnihilator _).mp (hφ i) _ hv.2
    simpa [M, map_sum] using hz
  exact (mul_eq_zero.mp hs).resolve_left hl

/-- Multiplication by ε only sees the constant determinant. -/
private theorem eps_mul_det_firstMinor (T : End F V) (hr : finrank F (H.map P.mkQ) < n)
    (hφ : ∀ i, φ i ∈ P.dualAnnihilator) (hx : ∀ i, x i ∈ H) :
    ε * (firstMinorMatrix T φ x).det = 0 := by
  have hfst : (firstMinorMatrix T φ x).det.fst = 0 := by
    change (TrivSqZeroExt.fstHom F F F).toRingHom (firstMinorMatrix T φ x).det = 0
    rw [RingHom.map_det]
    exact constant_minor_eq_zero hr hφ hx
  apply TrivSqZeroExt.ext
  · simp
  · rw [DualNumber.snd_mul]
    simp [hfst]

/-- Replace a column by a combination vanishing modulo `P` at order zero.
The tangent condition turns this combination into ε times another admissible
column. Its determinant vanishes by the constant rank bound. -/
theorem firstMinor_eq_zero_of_rank_lt {T : End F V} (hr : finrank F (H.map P.mkQ) < n)
    (ht : ∀ v ∈ H ⊓ P, T v ∈ H ⊔ P)
    (hφ : ∀ i, φ i ∈ P.dualAnnihilator) (hx : ∀ i, x i ∈ H) :
    (firstMinorMatrix T φ x).det = 0 := by
  obtain ⟨c, l, hl, hv⟩ := column_relation hr hx
  obtain ⟨w, hw, z, hz, heq⟩ := Submodule.mem_sup.mp (ht _ hv)
  let M := firstMinorMatrix T φ x
  let d : Fin n → DualNumber F := fun i ↦ TrivSqZeroExt.inl (c i)
  let wcol : Fin n → DualNumber F := fun i ↦ ⟨φ i w, φ i (T w)⟩
  have hcol : (fun i ↦ ∑ a, d a • M i a) = (ε : DualNumber F) • wcol := by
    funext i
    have hc := (Submodule.mem_dualAnnihilator _).mp (hφ i) _ hv.2
    have hc' : φ i (T (∑ a, c a • x a)) = φ i w := by
      rw [← heq, map_add, (Submodule.mem_dualAnnihilator _).mp (hφ i) _ hz, add_zero]
    simp only [map_sum, map_smul, smul_eq_mul] at hc hc'
    change (∑ a, (TrivSqZeroExt.inl (c a) : DualNumber F) * M i a) = ε * wcol i
    have hf (a : Fin n) : (M i a).fst = φ i (x a) := rfl
    have hs (a : Fin n) : (M i a).snd = φ i (T (x a)) := rfl
    have hfw : (wcol i).fst = φ i w := rfl
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hf, hc]
    · rw [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, DualNumber.fst_eps, zero_mul,
        DualNumber.snd_eps, one_mul, zero_add, hfw]
      simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hs,
        zero_mul, add_zero, hc']
  have hup : M.updateCol l wcol = firstMinorMatrix T φ (Function.update x l w) := by
    apply Matrix.ext
    intro i a
    by_cases h : a = l
    · subst a
      rw [Matrix.updateCol_self]
      change wcol i = (⟨φ i (Function.update x l w l), φ i (T (Function.update x l w l))⟩ :
        DualNumber F)
      rw [Function.update_self]
    · rw [Matrix.updateCol_ne h]
      change M i a = (⟨φ i (Function.update x l w a), φ i (T (Function.update x l w a))⟩ :
        DualNumber F)
      rw [Function.update_of_ne h]
      rfl
  have hx' (a : Fin n) : Function.update x l w a ∈ H := by
    by_cases ha : a = l
    · simpa [ha] using hw
    · rw [Function.update_of_ne ha]
      exact hx a
  have he := Matrix.det_updateCol_sum M l d
  rw [hcol, Matrix.det_updateCol_smul, hup, eps_mul_det_firstMinor T hr hφ hx',
    smul_eq_mul] at he
  have hu : IsUnit (d l) := IsUnit.map (TrivSqZeroExt.inlHom F F) (isUnit_iff_ne_zero.mpr hl)
  exact hu.mul_left_cancel (by rw [mul_zero]; exact he.symm)

/-- At exact intersection rank, the linearized rank condition forces
all minors of the expected size to vanish over the dual numbers. -/
theorem firstMinor_eq_zero {T : End F V}
    (hexact : finrank F (H ⊓ P : Submodule F V) = j)
    (ht : ∀ v ∈ H ⊓ P, T v ∈ H ⊔ P)
    {φ : Fin (finrank F H - j + 1) → Dual F V} {x : Fin (finrank F H - j + 1) → V}
    (hφ : ∀ i, φ i ∈ P.dualAnnihilator) (hx : ∀ i, x i ∈ H) :
    (firstMinorMatrix T φ x).det = 0 :=
  firstMinor_eq_zero_of_rank_lt (by rw [finrank_image_mkQ, hexact]; exact Nat.lt_succ_self _)
    ht hφ hx

/-- Specialization to the undeformed columns, viewed over the dual numbers. -/
theorem firstMinor_zero_velocity (hexact : finrank F (H ⊓ P : Submodule F V) = j)
    {φ : Fin (finrank F H - j + 1) → Dual F V} {x : Fin (finrank F H - j + 1) → V}
    (hφ : ∀ i, φ i ∈ P.dualAnnihilator) (hx : ∀ i, x i ∈ H) :
    (firstMinorMatrix 0 φ x).det = 0 :=
  firstMinor_eq_zero hexact (by intro v _; simp) hφ hx

open Polynomial

/-- Base change along ε ↦ X² transfers a dual-number test to the previously
proved lifting theorem with velocity zero and quadratic coefficient `T`. -/
private def dualToCube (F : Type*) [Field F] :
    DualNumber F →+* (F[X] ⧸ Ideal.span ({(X : F[X]) ^ 3} : Set F[X])) where
  toFun z := Ideal.Quotient.mk _ (C z.fst + X ^ 2 * C z.snd)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add]
    congr 1
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
    ring
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-X * C a.snd * C b.snd, ?_⟩
    simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, map_mul, map_add]
    ring

/-- At exact rank, the usual coordinate minors vanish over the dual numbers
if and only if the velocity takes the kernel into the unperturbed image
after projection. Both bases may be chosen independently of the velocity. -/
theorem firstMinor_iff_tangent [Finite I] (T : End F V)
    (b : Basis J F H) (c : Basis I F (V ⧸ P))
    (hexact : finrank F (H ⊓ P : Submodule F V) = j) :
    (∀ (r : Fin (finrank F H - j + 1) ↪ I) (s : Fin (finrank F H - j + 1) ↪ J),
      ((firstMinorMatrix T (fun i ↦ (c.coord i).comp P.mkQ)
        (fun l ↦ (b l).val)).submatrix r s).det = 0) ↔
      ∀ v ∈ H ⊓ P, T v ∈ H ⊔ P := by
  constructor
  · intro hm
    have hcube : MinorsModCube (finrank F H - j + 1) (quotientJetMatrix 0 T b c) := by
      apply minorsModCube_iff_zero.mpr
      intro r s
      have h := congrArg (dualToCube F) (hm r s)
      rw [RingHom.map_det_submatrix, map_zero] at h
      refine Eq.trans (congrArg Matrix.det ?_) h
      apply Matrix.ext
      intro i l
      let f := (c.coord (r i)).comp P.mkQ
      let u := (b (s l)).val
      change Ideal.Quotient.mk _ (minorEntry 0 T f u) =
        Ideal.Quotient.mk _ (C (f u) + X ^ 2 * C (f (T u)))
      simp [minorEntry]
    have hl := secondLift_of_minors_mod_cube b c hexact hcube
    intro v hv
    obtain ⟨w, _, _, hz⟩ := hl v hv
    simpa using hz
  · intro ht r s
    apply firstMinor_eq_zero (T := T) (φ := fun i ↦ (c.coord (r i)).comp P.mkQ)
      (x := fun l ↦ (b (s l)).val) hexact ht
    · intro i
      rw [← span_quotientJet_rows c]
      exact Submodule.subset_span ⟨r i, rfl⟩
    · exact fun l ↦ (b (s l)).property

end ThreePlane
