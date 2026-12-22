module

public import Schubert.GeometricBranch

@[expose] public section

/-! # Affine generators along the ramification divisor

Residue field equality at the generic point writes an arbitrary section
on the source as a ratio from the target modulo a uniformizer. Clearing
denominators gives an identity in the original affine ring.
-/

noncomputable section
namespace Schubert.SpreadDouble
open IsLocalRing

variable {A B L P : Type*} [CommRing A] [CommRing B] [CommRing L] [CommRing P]
    [Algebra A L] [Algebra B P] (M : Submonoid A) (N : Submonoid B)
    [IsLocalization M L] [IsLocalization N P]

include M in
theorem clear_multiple (u a : A) (h : algebraMap A L a ∣ algebraMap A L u) :
    ∃ c d : A, IsUnit (algebraMap A L c) ∧ c*u = a*d := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨⟨d,c⟩,he⟩ := IsLocalization.surj M w
  change w * algebraMap A L c = algebraMap A L d at he
  have rel : algebraMap A L ((c : A)*u) = algebraMap A L (a*d) := by
    rw [map_mul,map_mul,hw,← he,mul_comm (algebraMap A L c),mul_assoc]
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists M L).mp rel
  refine ⟨t*c,t*d,?_,?_⟩
  · rw [map_mul]
    exact (IsLocalization.map_units L t).mul (IsLocalization.map_units L c)
  · rw [mul_assoc,ht,mul_left_comm]

include M N in
theorem clear_ratio [IsLocalRing L] (g : B →+* A) (φ : P →+* L)
    (comm : ∀ b : B, algebraMap A L (g b) = φ (algebraMap B P b))
    (a : A) (gen : maximalIdeal L = Ideal.span {algebraMap A L a})
    (u : A) (h : ∃ w : P, algebraMap A L u - φ w ∈ maximalIdeal L) :
    ∃ (b s : B) (c d : A), IsUnit (algebraMap A L c) ∧ IsUnit (algebraMap A L (g s)) ∧
      c * (g s * u - g b) = a*d := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj N w
  change w * algebraMap B P s = algebraMap B P b at he
  have hd : algebraMap A L a ∣ algebraMap A L (g s * u - g b) := by
    rw [← Ideal.mem_span_singleton,← gen,map_sub,map_mul,comm,comm,← he,map_mul,mul_comm (φ _),
      ← sub_mul]
    exact Ideal.mul_mem_right _ _ hw
  obtain ⟨c,d,hc,cd⟩ := clear_multiple M _ _ hd
  refine ⟨b,s,c,d,hc,?_,cd⟩
  rw [comm]
  exact (IsLocalization.map_units P s).map φ

theorem generates [IsDomain L] [IsDiscreteValuationRing L]
    (a : L) (ha : a ∈ maximalIdeal L) (hn : a ∉ maximalIdeal L ^ 2) :
    maximalIdeal L = Ideal.span {a} := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible L
  rw [ht.maximalIdeal_eq,Ideal.mem_span_singleton] at ha
  obtain ⟨u,rfl⟩ := ha
  have hu : IsUnit u := by
    by_contra ne
    rw [sq] at hn
    exact hn (Ideal.mul_mem_mul (show t ∈ maximalIdeal L from ht.not_isUnit) ne)
  rw [ht.maximalIdeal_eq,Ideal.span_singleton_mul_right_unit hu]

end Schubert.SpreadDouble
