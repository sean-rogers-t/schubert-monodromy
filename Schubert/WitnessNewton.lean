module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

/-! # Unique lifting of equations with an invertible divided difference

Only an exact difference formula is needed. Along one residue fiber
suppose all chord matrices reduce to the same invertible matrix.
Each correction then improves the error by one power of the kernel.
There is no restriction on the length of the nilpotent thickening or
the number of generators of its kernel.
-/

namespace Schubert.Witness
open Matrix

variable {R S J : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  (onto : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))

include onto nil in
theorem unit_of_reduction {x : R} (u : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := onto (↑u.unit⁻¹)
  have hxy : 1 - x*y ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,hy]
    exact sub_eq_zero.mpr (Units.mul_inv u.unit).symm
  obtain ⟨n,hn⟩ := nil
  have h : IsNilpotent (1 - x*y) := by
    refine ⟨n,Ideal.mem_bot.mp ?_⟩
    simpa only [hn,Ideal.zero_eq_bot] using Ideal.pow_mem_pow hxy n
  exact isUnit_of_mul_isUnit_left (show IsUnit (x*y) by
    simpa only [sub_sub_cancel] using h.isUnit_one_sub)

variable [Fintype J] [DecidableEq J]

include onto nil in
theorem chord_lift (p₀ : J → S) (f : (J → R) → J → R)
    (A : (J → R) → (J → R) → Matrix J J R) (M : Matrix J J S)
    (unit : IsUnit M.det)
    (diff : ∀ p q, f p - f q = A p q *ᵥ (p - q))
    (red : ∀ p, φ ∘ p = p₀ → φ ∘ f p = 0)
    (chord : ∀ p q, φ ∘ p = p₀ → φ ∘ q = p₀ → (A p q).map φ = M) :
    ∃! p, φ ∘ p = p₀ ∧ f p = 0 := by
  have inv (p q) (hp : φ ∘ p = p₀) (hq : φ ∘ q = p₀) : IsUnit (A p q).det := by
    apply unit_of_reduction φ onto nil
    rw [φ.map_det]
    change IsUnit ((A p q).map φ).det
    rw [chord p q hp hq]
    exact unit
  have approx (n : ℕ) : ∃ p, φ ∘ p = p₀ ∧ ∀ i, f p i ∈ RingHom.ker φ ^ n := by
    induction n with
    | zero =>
      choose p hp using fun j => onto (p₀ j)
      exact ⟨p,funext hp,fun i => by simp⟩
    | succ n ih =>
      obtain ⟨p,hp,h⟩ := ih
      let B := (A p p)⁻¹
      let q := p - B *ᵥ f p
      have hq : φ ∘ q = p₀ := by
        funext j
        change φ (p j - (B *ᵥ f p) j) = p₀ j
        rw [map_sub,φ.map_mulVec,red p hp,mulVec_zero,Pi.zero_apply,sub_zero]
        exact congrFun hp j
      have eq : f q = ((A p p - A q p) * B) *ᵥ f p := by
        have hd := diff q p
        rw [show q - p = -(B *ᵥ f p) from sub_right_comm _ _ _ |>.trans
          (by rw [sub_self,zero_sub]),mulVec_neg,mulVec_mulVec] at hd
        rw [Matrix.sub_mul,show A p p * B = 1 from mul_nonsing_inv _ (inv p p hp hp),
          sub_mulVec,one_mulVec,sub_eq_add_neg,add_comm]
        exact sub_eq_iff_eq_add.mp hd
      refine ⟨q,hq,?_⟩
      have mat : ((A p p - A q p) * B).map φ = 0 := by
        rw [Matrix.map_mul, Matrix.map_sub φ (map_sub φ),chord p p hp hp,chord q p hq hp,
          sub_self,zero_mul]
      intro i
      rw [eq,pow_succ']
      apply Submodule.sum_mem
      intro j _
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (congrArg (fun D => D i j) mat)) (h j)
  obtain ⟨n,hn⟩ := nil
  obtain ⟨p,hp,h⟩ := approx n
  have zero : f p = 0 := by
    funext i
    exact Ideal.mem_bot.mp (by simpa only [hn,Ideal.zero_eq_bot] using h i)
  refine ⟨p,⟨hp,zero⟩,?_⟩
  rintro q ⟨hq,hzero⟩
  have eq := diff p q
  rw [zero,hzero,sub_self] at eq
  have h := congrArg (A p q)⁻¹.mulVec eq
  rw [mulVec_zero,mulVec_mulVec,nonsing_inv_mul _ (inv p q hp hq),one_mulVec] at h
  exact (sub_eq_zero.mp h.symm).symm

end Schubert.Witness
