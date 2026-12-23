module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Counting the points of a geometric fiber with one double factor

Maps from a finite product to a field choose exactly one factor.
A scalar factor and a dual number factor each admit a unique rational
point. Only the latter contributes one extra dimension to the fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Module
open scoped TensorProduct

variable {Ω : Type*} [Field Ω]

section Product

variable {I : Type*} (P : I → Type*) [∀ i, CommRing (P i)] [∀ i, Algebra Ω (P i)]

/-- A rational point of a factor gives a point of the product algebra
by composing with that projection. -/
def factorPoint (q : Σ i, P i →ₐ[Ω] Ω) : ((i : I) → P i) →ₐ[Ω] Ω :=
  q.2.comp (Pi.evalAlgHom Ω P q.1)

theorem factorPoint_injective : Function.Injective (factorPoint (Ω := Ω) P) := by
  classical
  rintro ⟨i, f⟩ ⟨j, g⟩ h
  change f.comp (Pi.evalAlgHom Ω P i) = g.comp (Pi.evalAlgHom Ω P j) at h
  have hij : i = j := by
    by_contra hne
    have he := DFunLike.congr_fun h (Pi.single i 1)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.evalAlgHom_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), map_one, map_zero] at he
    exact one_ne_zero he
  subst j
  have hfg : f = g := by
    apply AlgHom.ext
    intro x
    simpa using DFunLike.congr_fun h (Pi.single i x)
  rw [hfg]

/-- The coordinate idempotents sum to one. A factor whose idempotent has
nonzero image therefore supports the whole point. -/
theorem factorPoint_surjective [Fintype I] :
    Function.Surjective (factorPoint (Ω := Ω) P) := by
  classical
  intro f
  have hn : (∑ i, f (Pi.single i 1)) ≠ 0 := by
    rw [← map_sum, Finset.univ_sum_single (fun i => (1 : P i))]
    change f 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hone : f (Pi.single i 1) = 1 := by
    have hid : IsIdempotentElem (f (Pi.single i 1)) := by
      change f (Pi.single i 1) * f (Pi.single i 1) = f (Pi.single i 1)
      rw [← map_mul, ← Pi.single_mul, one_mul]
    exact hid.eq_zero_or_one.resolve_left hi
  have hfx (x : (i : I) → P i) : f (Pi.single i (x i)) = f x := by
    have he := congrArg f (Pi.single_mul_left (f := x) (i := i) 1)
    rwa [one_mul, map_mul, hone, one_mul] at he
  let g : P i →ₐ[Ω] Ω :=
    { toFun := fun y => f (Pi.single i y)
      map_one' := hone
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun x y => by rw [Pi.single_add, map_add]
      map_mul' := fun x y => by rw [Pi.single_mul, map_mul]
      commutes' := fun r => (hfx (algebraMap Ω ((i : I) → P i) r)).trans (f.commutes r) }
  exact ⟨⟨i, g⟩, AlgHom.ext hfx⟩

/-- Points of a finite product of algebras form the disjoint union of
their point sets. The factors can have different types. -/
def productPoints [Fintype I] :
    (Σ i, P i →ₐ[Ω] Ω) ≃ (((i : I) → P i) →ₐ[Ω] Ω) :=
  Equiv.ofBijective (factorPoint P) ⟨factorPoint_injective P, factorPoint_surjective P⟩

end Product

/-- Nilpotence forces every field-valued point to kill the infinitesimal. -/
theorem dualPoint_eps (f : DualNumber Ω →ₐ[Ω] Ω) : f DualNumber.eps = 0 := by
  apply mul_self_eq_zero.mp
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- The unique rational point of the dual numbers is the scalar projection. -/
@[instance_reducible]
def uniqueDualPoint (Ω : Type*) [Field Ω] : Unique (DualNumber Ω →ₐ[Ω] Ω) where
  default := TrivSqZeroExt.fstHom Ω Ω Ω
  uniq f := DualNumber.algHom_ext (dualPoint_eps f)

/-- Scalar and infinitesimal parts each contribute one dimension. -/
theorem dualNumber_finrank (Ω : Type*) [Field Ω] : finrank Ω (DualNumber Ω) = 2 := by
  let E : DualNumber Ω ≃ₗ[Ω] Ω × Ω :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [E.finrank_eq, finrank_prod, finrank_self]

section Split

variable {I : Type*} {P : I → Type*} [∀ i, CommRing (P i)] [∀ i, Algebra Ω (P i)]
variable {i₀ : I}

/-- Every factor of a split fiber with one dual-number factor has one point. -/
@[instance_reducible]
def uniqueFactorPoint (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) (i : I) : Unique (P i →ₐ[Ω] Ω) := by
  classical
  by_cases hi : i = i₀
  · subst i
    letI := uniqueDualPoint Ω
    exact ((Classical.choice h₀).arrowCongr (AlgEquiv.refl (R := Ω) (A₁ := Ω))).unique
  · letI : Unique (Ω →ₐ[Ω] Ω) := ⟨⟨AlgHom.id Ω Ω⟩, fun _ => Subsingleton.elim _ _⟩
    exact ((Classical.choice (h i hi)).arrowCongr (AlgEquiv.refl (R := Ω) (A₁ := Ω))).unique

variable [Fintype I]

/-- The dual-number factor raises the dimension by exactly one compared
with a product of scalar factors on the same index set. -/
theorem split_finrank (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) :
    finrank Ω ((i : I) → P i) = Fintype.card I + 1 := by
  classical
  have hd (i : I) : finrank Ω (P i) = 1 + (if i = i₀ then 1 else 0) := by
    by_cases hi : i = i₀
    · subst i
      obtain ⟨e⟩ := h₀
      rw [e.toLinearEquiv.finrank_eq, dualNumber_finrank, ite_eq_left rfl]
    · obtain ⟨e⟩ := h i hi
      rw [e.toLinearEquiv.finrank_eq, finrank_self, ite_eq_right hi, add_zero]
  have hm (i : I) : Module.Finite Ω (P i) := by
    apply Module.finite_of_finrank_eq_succ (n := if i = i₀ then 1 else 0)
    rw [hd, add_comm]
  rw [finrank_pi_fintype]
  simp_rw [hd]
  rw [Finset.sum_add_distrib]
  simp

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R Ω] [Algebra R S]

/-- Point labels supplied by the split geometric fiber. -/
def splitPointEquiv (e : (Ω ⊗[R] S) ≃ₐ[Ω] ((i : I) → P i))
    (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) : (S →ₐ[R] Ω) ≃ I := by
  letI := uniqueFactorPoint h₀ h
  exact (AlgHom.liftEquiv R Ω S Ω).trans
    ((e.arrowCongr (AlgEquiv.refl (R := Ω) (A₁ := Ω))).trans
      ((productPoints (Ω := Ω) P).symm.trans (Equiv.sigmaUnique I (fun i => P i →ₐ[Ω] Ω))))

theorem splitPoints_finite (e : (Ω ⊗[R] S) ≃ₐ[Ω] ((i : I) → P i))
    (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) : Finite (S →ₐ[R] Ω) :=
  Finite.of_injective _ (splitPointEquiv e h₀ h).injective

theorem splitPoints_card (e : (Ω ⊗[R] S) ≃ₐ[Ω] ((i : I) → P i))
    (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) : Nat.card (S →ₐ[R] Ω) = Fintype.card I :=
  (Nat.card_congr (splitPointEquiv e h₀ h)).trans Nat.card_eq_fintype_card

/-- A fiber split into one dual-number factor and otherwise scalar factors
has one fewer geometric point than its vector space dimension. Neither a
finiteness assumption on S nor a characteristic assumption is needed. -/
theorem card_add_one_eq_finrank (e : (Ω ⊗[R] S) ≃ₐ[Ω] ((i : I) → P i))
    (h₀ : Nonempty (P i₀ ≃ₐ[Ω] DualNumber Ω))
    (h : ∀ i ≠ i₀, Nonempty (P i ≃ₐ[Ω] Ω)) :
    Nat.card (S →ₐ[R] Ω) + 1 = finrank Ω (Ω ⊗[R] S) := by
  rw [splitPoints_card e h₀ h, e.toLinearEquiv.finrank_eq, split_finrank h₀ h]

end Split

end ThreePlane.Cover
