module

public import Schubert.ParameterOrder

@[expose] public section

/-! # Clearing denominators in a local square equation -/

noncomputable section
namespace Schubert.Parameter
open IsLocalRing Stalk

variable {A B L P : Type*} [CommRing A] [CommRing B] [CommRing L] [CommRing P]
    [IsLocalRing L] [IsLocalRing P] [Algebra A L] [Algebra B P]
    (M : Submonoid A) (N : Submonoid B) [IsLocalization M L] [IsLocalization N P]

omit [IsLocalRing L] in
include M in
theorem clear_unit (x y : A) (u : L) (hu : IsUnit u)
    (eq : algebraMap A L x = algebraMap A L y * u) :
    ∃ c d : A, IsUnit (algebraMap A L c) ∧ IsUnit (algebraMap A L d) ∧ c*x = y*d := by
  obtain ⟨⟨d,c⟩,he⟩ := IsLocalization.surj M u
  change u * algebraMap A L c = algebraMap A L d at he
  have rel : algebraMap A L ((c : A)*x) = algebraMap A L (y*d) := by
    rw [map_mul,map_mul,eq,← he,mul_comm (algebraMap A L c),mul_assoc]
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists M L).mp rel
  refine ⟨t*c,t*d,?_,?_,?_⟩
  · rw [map_mul]
    exact (IsLocalization.map_units L t).mul (IsLocalization.map_units L c)
  · rw [map_mul,← he]
    exact (IsLocalization.map_units L t).mul (hu.mul (IsLocalization.map_units L c))
  · rw [mul_assoc,ht,mul_left_comm]

include M N in
theorem clear_square (g : B →+* A) (φ : P →+* L)
    (comm : ∀ b : B, algebraMap A L (g b) = φ (algebraMap B P b))
    (sq : ExactSquare φ) :
    ∃ (a : A) (b : B) (c d : A), algebraMap A L a ∈ maximalIdeal L ∧
      algebraMap A L a ∉ maximalIdeal L ^ 2 ∧ algebraMap B P b ∈ maximalIdeal P ∧
      algebraMap B P b ∉ maximalIdeal P ^ 2 ∧ IsUnit (algebraMap A L c) ∧
      IsUnit (algebraMap A L d) ∧ c*g b = a^2*d := by
  obtain ⟨x,y,u,hx,hx₂,hy,hy₂,hu,eq,-⟩ := sq
  obtain ⟨⟨a,r⟩,ha⟩ := IsLocalization.surj M x
  obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj N y
  change x * algebraMap A L r = algebraMap A L a at ha
  change y * algebraMap B P s = algebraMap B P b at hb
  have hr := IsLocalization.map_units L r
  have hs := IsLocalization.map_units P s
  let t := algebraMap A L r
  let v := (↑(hr.pow 2).unit⁻¹ : L)
  have hv : t^2*v = 1 := (hr.pow 2).unit.mul_inv
  have rel : algebraMap A L (g b) = algebraMap A L (a^2) * (v * (u * φ (algebraMap B P s))) := by
    rw [comm,← hb,map_mul,eq,map_pow,← ha,mul_pow,mul_assoc,mul_assoc,← mul_assoc (algebraMap A L _ ^ 2),
      hv,one_mul]
  obtain ⟨c,d,hc,hd,cd⟩ := clear_unit M _ _ _
    ((hr.pow 2).unit⁻¹.isUnit.mul (hu.mul (hs.map φ))) rel
  refine ⟨a,b,c,d,?_,?_,?_,?_,hc,hd,cd⟩
  · rwa [← ha,Ideal.mul_unit_mem_iff_mem _ hr]
  · rwa [← ha,Ideal.mul_unit_mem_iff_mem _ hr]
  · rwa [← hb,Ideal.mul_unit_mem_iff_mem _ hs]
  · rwa [← hb,Ideal.mul_unit_mem_iff_mem _ hs]

end Schubert.Parameter
