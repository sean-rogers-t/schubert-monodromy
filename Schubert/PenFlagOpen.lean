module

public import Schubert.PenFlagChange
public import Schubert.PenFlagRepresent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Nonempty open sets of actual flags

The image of a principal open of adapted frames is open on flags:
any representative can be changed into a good one by an affine change
of coefficients that preserves every flag. Pulling back the polynomial
gives a principal neighborhood of the original representative.
-/

noncomputable section
namespace Schubert.PenFlag
open FrameMap Module MvPolynomial

variable {α β ι K : Type} [Field K] [Fintype β] {a : ι → ℕ}

private theorem affine_polynomial {J : Type} [Fintype J] (T : (J → K) →ₗ[K] (J → K))
    (c : J → K) (R : MvPolynomial J K) :
    ∃ p : MvPolynomial J K, ∀ x : J → K, aeval x p = aeval (T x + c) R := by
  let b := Pi.basisFun K J
  let q (j : J) : MvPolynomial J K := (∑ k, X k * C (T (b k) j)) + C (c j)
  refine ⟨aeval q R,fun x => ?_⟩
  rw [comp_aeval_apply]
  congr 2
  funext j
  have ex : (∑ k, x k • b k) = x := by simpa only [b,Pi.basisFun_repr] using b.sum_repr x
  have hx := congrArg (fun z => T z j) ex
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hx
  simp [q,hx]

/-- The image of a principal open under the map forgetting the adapted
frames. Membership requires just one good choice of coordinates. -/
def flagImage (i : ι) (R : MvPolynomial (Coeff α β a) K) : Set (Flag K α β a i) :=
  {P | ∃ (x v : TgtIdx α β a → K) (h : Adapted i x v),
    aeval (Sum.elim x v) R ≠ 0 ∧ flagOf i x v h = P}

variable [Fintype α] [Fintype ι]

/-- Every adapted representative of a flag in the image has an open
neighborhood of representatives remaining in the image. -/
theorem open_flagImage (i : ι) (R : MvPolynomial (Coeff α β a) K) :
    OpenFlags (flagImage i R) := by
  classical
  rintro x v h ⟨y,w,k,ne,eq⟩
  obtain ⟨T,c,e,hc⟩ := change_coefficients h k eq.symm
  obtain ⟨p,hp⟩ := affine_polynomial T c R
  refine ⟨p,by rwa [hp,e],?_⟩
  intro x' v' h' hn
  obtain ⟨y',w',k',e',eq'⟩ := hc x' v' h'
  exact ⟨y',w',k',by rwa [hp,e'] at hn,eq'⟩

variable (K : Type) [Field K] [Infinite K] [Algebra ℚ K]
    (hk : 0 < Fintype.card α) (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)

include hk pos cap in
theorem exists_adapted_nonzero (i : ι) (R : MvPolynomial (Coeff α β a) K) (hr : R ≠ 0) :
    ∃ (x v : TgtIdx α β a → K), Adapted i x v ∧ aeval (Sum.elim x v) R ≠ 0 := by
  obtain ⟨Q,hq,full⟩ := generic_extended hk pos cap
  let f := algebraMap ℚ K
  have hn : R * map f Q ≠ 0 := mul_ne_zero hr
    (fun e => hq (MvPolynomial.map_injective f f.injective (e.trans (map_zero _).symm)))
  obtain ⟨z,hz⟩ : ∃ z, eval z (R * map f Q) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  let x := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have e : z = Sum.elim x v := by funext j; cases j <;> rfl
  rw [e,map_mul,eval_map] at hz
  exact ⟨x,v,adapted_of_extended i (full K x v (right_ne_zero_of_mul hz)),
    by rw [aeval_eq_eval]; exact left_ne_zero_of_mul hz⟩

include hk pos cap in
/-- A nonzero polynomial in the coefficient tuples gives a nonempty
open of flags with representatives avoiding its zeros. -/
theorem descend (i : ι) (R : MvPolynomial (Coeff α β a) K) (hr : R ≠ 0) :
    ∃ U : Set (Flag K α β a i), U.Nonempty ∧ OpenFlags U ∧
      ∀ P ∈ U, ∃ (x v : TgtIdx α β a → K) (h : Adapted i x v),
        aeval (Sum.elim x v) R ≠ 0 ∧ flagOf i x v h = P := by
  obtain ⟨x,v,h,ne⟩ := exists_adapted_nonzero K hk pos cap i R hr
  exact ⟨flagImage i R,⟨_,x,v,h,ne,rfl⟩,open_flagImage i R,fun _ h' => h'⟩

include hk pos cap in
/-- Any two nonempty opens of flags meet. In particular the open
obtained by descent is dense. -/
theorem opens_meet {i : ι} {U V : Set (Flag K α β a i)}
    (hu : OpenFlags U) (hv : OpenFlags V) (nu : U.Nonempty) (nv : V.Nonempty) :
    (U ∩ V).Nonempty := by
  obtain ⟨P,hP⟩ := nu
  obtain ⟨Q,hQ⟩ := nv
  obtain ⟨x,v,h,rfl⟩ := flagOf_surjective P
  obtain ⟨y,w,k,rfl⟩ := flagOf_surjective Q
  obtain ⟨R,nr,r⟩ := hu x v h hP
  obtain ⟨S,ns,s⟩ := hv y w k hQ
  have ne : R * S ≠ 0 := mul_ne_zero (fun e => nr (by rw [e,map_zero]))
    (fun e => ns (by rw [e,map_zero]))
  obtain ⟨x',v',h',np⟩ := exists_adapted_nonzero K hk pos cap i (R * S) ne
  rw [map_mul] at np
  exact ⟨_,r x' v' h' (left_ne_zero_of_mul np),s x' v' h' (right_ne_zero_of_mul np)⟩

end Schubert.PenFlag
