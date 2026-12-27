module

public import ThreeGlobal.MovingAlgebra
public import Mathlib.RingTheory.Trace.Defs

/-!
# Multiplicities in a trace formula

A coordinate idempotent detects exactly the rational point on its
factor. Its trace is the dimension of that factor. In characteristic
zero the trace therefore counts the labels specializing to each point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.LocalLength ThreePlane.Cover Module

variable {L A X : Type*} [Field L] [CommRing A] [Algebra L A]

section Factor

variable {C : Type*} [CommRing C] [Algebra L C]

/-- The inclusion of a factor need only be linear. Multiplication by
its idempotent is projection onto that factor followed by inclusion. -/
private theorem factor_trace [Module.Finite L A] [Module.Finite L C]
    (ρ : A →ₐ[L] C) (σ : C →ₗ[L] A)
    (hs : ∀ u, ρ (σ u) = u) (hm : ∀ x, σ (ρ x) = σ 1 * x) :
    Algebra.trace L A (σ 1) = (finrank L C : L) := by
  have he : Algebra.lmul L A (σ 1) = σ.comp ρ.toLinearMap :=
    LinearMap.ext fun x => (hm x).symm
  have hid : ρ.toLinearMap.comp σ = LinearMap.id := LinearMap.ext hs
  rw [Algebra.trace_apply, he, LinearMap.trace_comp_comm', hid, LinearMap.trace_id]

/-- If the residue kernel is square-zero elementwise, the idempotent
can have nonzero value at only the residue point. -/
private theorem factor_unique (ρ : A →ₐ[L] C) (σ : C →ₗ[L] A) (τ : C →ₐ[L] L)
    (hm : ∀ x, σ (ρ x) = σ 1 * x)
    (ht : ∀ u, τ u = 0 → u * u = 0)
    (π : A →ₐ[L] L) (hp : π (σ 1) ≠ 0) : π = τ.comp ρ := by
  apply AlgHom.ext
  intro x
  let y := x - algebraMap L A (τ (ρ x))
  have hz : τ (ρ y) = 0 := by
    unfold y
    rw [map_sub, ρ.commutes, map_sub, τ.commutes]
    exact sub_self _
  have he : π (σ 1) * (π y * π y) = 0 := by
    rw [← map_mul, ← map_mul, ← hm, map_mul ρ, ht _ hz, map_zero, map_zero]
  have hy : π y = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)
  unfold y at hy
  rw [map_sub, π.commutes, sub_eq_zero] at hy
  exact hy

variable [CharZero L] [Module.Finite L A] [Module.Finite L C] [Fintype X]

/-- Reading the trace at a coordinate idempotent recovers the number
of labels at its point as a natural number. -/
private theorem factor_weight (q : X → (A →ₐ[L] L))
    (h : ∀ a : A, Algebra.trace L A a = ∑ x, q x a)
    (ρ : A →ₐ[L] C) (σ : C →ₗ[L] A) (τ : C →ₐ[L] L)
    (hs : ∀ u, ρ (σ u) = u) (hm : ∀ x, σ (ρ x) = σ 1 * x)
    (ht : ∀ u, τ u = 0 → u * u = 0)
    (π : A →ₐ[L] L) (hp : π (σ 1) ≠ 0) :
    Nat.card {x // q x = π} = finrank L C ∧ π = τ.comp ρ := by
  classical
  have he := factor_unique ρ σ τ hm ht π hp
  have hp1 : π (σ 1) = 1 := by rw [he, AlgHom.comp_apply, hs, map_one]
  have hv (x : X) : q x (σ 1) = if q x = π then 1 else 0 := by
    by_cases hx : q x = π
    · rw [ite_eq_left hx, hx, hp1]
    rw [ite_eq_right hx]
    by_contra hn
    exact hx ((factor_unique ρ σ τ hm ht _ hn).trans he.symm)
  refine ⟨Nat.cast_injective (R := L) ?_, he⟩
  rw [← factor_trace ρ σ hs hm, h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [hv, Finset.sum_boole]

end Factor

section Points

private theorem square_zero (u : DualNumber L) (hu : (TrivSqZeroExt.fstHom L L L) u = 0) :
    u * u = 0 := by
  change u.fst = 0 at hu
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, hu, zero_mul]
    rfl
  rw [TrivSqZeroExt.snd_mul, hu, zero_smul, MulOpposite.op_zero, zero_smul, add_zero]
  rfl

/-- The infinitesimal component on a dual-number factor is a tangent. -/
private theorem dual_tangent (ρ : A →ₐ[L] DualNumber L) (σ : DualNumber L →ₗ[L] A)
    (hs : ∀ u, ρ (σ u) = u) :
    TangentPoint ((TrivSqZeroExt.fstHom L L L).comp ρ) := by
  let d := (TrivSqZeroExt.sndHom L L).comp ρ.toLinearMap
  refine ⟨d, ?_, ?_⟩
  · intro x y
    change (ρ (x * y)).snd = (ρ x).fst * (ρ y).snd + (ρ x).snd * (ρ y).fst
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (ρ y).fst]
  intro hz
  have hh := LinearMap.congr_fun hz (σ DualNumber.eps)
  change (ρ (σ DualNumber.eps)).snd = 0 at hh
  rw [hs] at hh
  exact one_ne_zero hh

/-- The product rule at a scalar factor forces every tangent to vanish. -/
private theorem scalar_no_tangent (ρ : A →ₐ[L] L) (σ : L →ₗ[L] A)
    (hs : ∀ u, ρ (σ u) = u) (hm : ∀ x, σ (ρ x) = σ 1 * x) :
    ¬ TangentPoint ρ := by
  rintro ⟨d, hd, hn⟩
  apply hn
  apply LinearMap.ext
  intro x
  have he : ρ x • σ 1 = σ 1 * x := by
    rw [← map_smul, smul_eq_mul, mul_one, hm]
  have hv := congrArg d he
  rw [map_smul, smul_eq_mul, hd, hs, one_mul, mul_comm (ρ x)] at hv
  exact add_right_cancel ((zero_add _).trans hv).symm

end Points

section Split

variable {b m : ℕ}

/-- At least one coordinate idempotent has nonzero value at π.
Neither block of the product needs to be nonempty. -/
private theorem choose_coordinate
    (e : A ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L))) (π : A →ₐ[L] L) :
    (∃ i : Fin b, π (e.symm (Pi.single i 1, 0)) ≠ 0) ∨
    (∃ j : Fin m, π (e.symm (0, Pi.single j 1)) ≠ 0) := by
  let left (i : Fin b) : (Fin b → DualNumber L) × (Fin m → L) := (Pi.single i 1, 0)
  let right (j : Fin m) : (Fin b → DualNumber L) × (Fin m → L) := (0, Pi.single j 1)
  have hu : (∑ i, left i) + (∑ j, right j) = 1 := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, left, right, Finset.sum_const_zero, add_zero]
      exact Finset.univ_sum_single (fun _ : Fin b => (1 : DualNumber L))
    simp only [Prod.snd_add, Prod.snd_sum, left, right, Finset.sum_const_zero, zero_add]
    exact Finset.univ_sum_single (fun _ : Fin m => (1 : L))
  by_contra! hz
  have he := congrArg (fun z => π (e.symm z)) hu
  simp only [map_add, map_sum, map_one, left, right, hz.1, hz.2, Finset.sum_const_zero,
    add_zero] at he
  exact zero_ne_one he

variable [CharZero L] [Module.Finite L A] [Fintype X]

/-- Each dual-number coordinate contributes two labels, each scalar
coordinate contributes one. Exactly the former have a nonzero tangent. -/
theorem weight_cases (e : A ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (q : X → (A →ₐ[L] L)) (h : ∀ a : A, Algebra.trace L A a = ∑ x, q x a)
    (π : A →ₐ[L] L) :
    (Nat.card {x // q x = π} = 1 ∧ ¬ TangentPoint π) ∨
    (Nat.card {x // q x = π} = 2 ∧ TangentPoint π) := by
  rcases choose_coordinate e π with ⟨i, hi⟩ | ⟨j, hj⟩
  · let ρ : A →ₐ[L] DualNumber L :=
      (Pi.evalAlgHom L (fun _ : Fin b => DualNumber L) i).comp
        ((AlgHom.fst L _ _).comp e.toAlgHom)
    let σ : DualNumber L →ₗ[L] A :=
      e.symm.toAlgHom.toLinearMap.comp ((LinearMap.inl L _ _).comp
        (LinearMap.single L (fun _ : Fin b => DualNumber L) i))
    have hρ (x : A) : ρ x = (e x).1 i := rfl
    have hσ (u : DualNumber L) : σ u = e.symm (Pi.single i u, 0) := rfl
    have hs (u : DualNumber L) : ρ (σ u) = u := by
      simp only [hρ, hσ, e.apply_symm_apply, Pi.single_eq_same]
    have hm (x : A) : σ (ρ x) = σ 1 * x := by
      apply e.injective
      rw [hσ, hσ, e.apply_symm_apply, map_mul, e.apply_symm_apply, hρ]
      apply Prod.ext
      · exact (congrArg (Pi.single i) (one_mul ((e x).1 i)).symm).trans
          (Pi.single_mul_left (f := (e x).1) 1)
      exact (zero_mul (e x).2).symm
    have : Module.Finite L (DualNumber L) :=
      Module.finite_of_finrank_eq_succ (n := 1) (dualNumber_finrank L)
    obtain ⟨hw, he⟩ := factor_weight q h ρ σ (TrivSqZeroExt.fstHom L L L)
      hs hm square_zero π hi
    exact Or.inr ⟨hw.trans (dualNumber_finrank L), he.symm ▸ dual_tangent ρ σ hs⟩
  · let ρ : A →ₐ[L] L := (Pi.evalAlgHom L (fun _ : Fin m => L) j).comp
      ((AlgHom.snd L _ _).comp e.toAlgHom)
    let σ : L →ₗ[L] A := e.symm.toAlgHom.toLinearMap.comp ((LinearMap.inr L _ _).comp
      (LinearMap.single L (fun _ : Fin m => L) j))
    have hρ (x : A) : ρ x = (e x).2 j := rfl
    have hσ (u : L) : σ u = e.symm (0, Pi.single j u) := rfl
    have hs (u : L) : ρ (σ u) = u := by
      simp only [hρ, hσ, e.apply_symm_apply, Pi.single_eq_same]
    have hm (x : A) : σ (ρ x) = σ 1 * x := by
      apply e.injective
      rw [hσ, hσ, e.apply_symm_apply, map_mul, e.apply_symm_apply, hρ]
      apply Prod.ext
      · exact (zero_mul (e x).1).symm
      exact (congrArg (Pi.single j) (one_mul ((e x).2 j)).symm).trans
        (Pi.single_mul_left (f := (e x).2) 1)
    obtain ⟨hw, he⟩ := factor_weight q h ρ σ (AlgHom.id L L) hs hm
      (fun u hu => by change u = 0 at hu; rw [hu, zero_mul]) π hj
    change π = ρ at he
    exact Or.inl ⟨hw.trans (finrank_self L), he.symm ▸ scalar_no_tangent ρ σ hs hm⟩

/-- No rational point can carry more than two labels. -/
theorem weight_le_two (e : A ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (q : X → (A →ₐ[L] L)) (h : ∀ a : A, Algebra.trace L A a = ∑ x, q x a)
    (π : A →ₐ[L] L) : Nat.card {x // q x = π} ≤ 2 := by
  rcases weight_cases e q h π with ⟨hw, _⟩ | ⟨hw, _⟩ <;> omega

/-- Multiplicity two is exactly the presence of a nonzero tangent. -/
theorem weight_two_iff (e : A ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (q : X → (A →ₐ[L] L)) (h : ∀ a : A, Algebra.trace L A a = ∑ x, q x a)
    (π : A →ₐ[L] L) : Nat.card {x // q x = π} = 2 ↔ TangentPoint π := by
  rcases weight_cases e q h π with ⟨hw, ht⟩ | ⟨hw, ht⟩ <;> simp [hw, ht]

/-- Multiplicity one is exactly the absence of a nonzero tangent. -/
theorem weight_one_iff (e : A ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (q : X → (A →ₐ[L] L)) (h : ∀ a : A, Algebra.trace L A a = ∑ x, q x a)
    (π : A →ₐ[L] L) : Nat.card {x // q x = π} = 1 ↔ ¬ TangentPoint π := by
  rcases weight_cases e q h π with ⟨hw, ht⟩ | ⟨hw, ht⟩ <;> simp [hw, ht]

end Split

end ThreePlane.Moving
