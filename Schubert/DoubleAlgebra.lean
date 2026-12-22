module

public import Schubert.DoubleVertical
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! # Identification of a local double-point algebra with the dual numbers -/

noncomputable section
namespace Schubert.Double
open IsLocalRing DualNumber TrivSqZeroExt

variable {A K : Type*} [CommRing A] [IsLocalRing A] [Field K] [Algebra K A]
    {J : Ideal A} (ρ : A →ₐ[K] K) [IsLocalHom ρ.toRingHom]

omit [IsLocalHom ρ.toRingHom] in
theorem residual (x : A) : x - algebraMap K A (ρ x) ∈ maximalIdeal A := by
  by_contra h
  have z := ((notMem_maximalIdeal.mp h).map ρ).ne_zero
  rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self] at z
  exact z rfl

theorem aug_zero {x : A} (h : x ∈ maximalIdeal A) : ρ x = 0 := by
  by_contra no
  exact (notMem_maximalIdeal.mpr (IsLocalHom.map_nonunit (f:=ρ.toRingHom) x
    (isUnit_iff_ne_zero.mpr no))) h

omit [IsLocalHom ρ.toRingHom] in
theorem normal_form (t : A) (sq : t^2 ∈ J)
    (gen : maximalIdeal A ≤ J ⊔ Ideal.span {t}) (x : A) :
    ∃ d : K, x - (algebraMap K A (ρ x) + algebraMap K A d * t) ∈ J := by
  have kill (u : A) (hu : u ∈ maximalIdeal A) : u * t ∈ J := by
    obtain ⟨r,hr,s,hs,eq⟩ := Submodule.mem_sup.mp (gen hu)
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [← eq,add_mul,mul_right_comm t c t,← pow_two]
    exact J.add_mem (J.mul_mem_right _ hr) (J.mul_mem_right _ sq)
  obtain ⟨r,hr,s,hs,eq⟩ := Submodule.mem_sup.mp (gen (residual ρ x))
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨ρ c,?_⟩
  rw [← sub_sub,← eq,show r + t*c - algebraMap K A (ρ c) * t =
    r + (c - algebraMap K A (ρ c)) * t from by ring]
  exact J.add_mem hr (kill _ (residual ρ c))

include ρ in
theorem dual_equiv (h : DoublePoint J) :
    Nonempty (K[ε] ≃ₐ[K] A ⧸ J) := by
  obtain ⟨sub,t,ht,nt,sq,gen⟩ := h
  let q := Ideal.Quotient.mkₐ K J
  have nil : q t * q t = 0 := by
    rw [← map_mul,← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr sq
  let f : K[ε] →ₐ[K] A ⧸ J :=
    DualNumber.lift ⟨(Algebra.ofId K _,q t),nil,fun _ => Commute.all _ _⟩
  have form (z : K[ε]) :
      f z = q (algebraMap K A z.fst + algebraMap K A z.snd * t) := by
    rw [map_add,map_mul,q.commutes,q.commutes]
    rfl
  refine ⟨AlgEquiv.ofBijective f ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    rw [form] at hz
    have mem : algebraMap K A z.fst + algebraMap K A z.snd * t ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    have first := aug_zero ρ (sub mem)
    rw [map_add,map_mul,ρ.commutes,ρ.commutes,aug_zero ρ ht,mul_zero,add_zero] at first
    change z.fst = 0 at first
    rw [first,map_zero,zero_add,mul_comm] at mem
    have second : z.snd = 0 := by
      by_contra ne
      have unit := (isUnit_iff_ne_zero.mpr ne).map (algebraMap K A)
      exact nt ((Ideal.mul_unit_mem_iff_mem _ unit).mp mem)
    exact TrivSqZeroExt.ext first second
  · intro b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨d,hd⟩ := normal_form ρ t sq gen x
    refine ⟨(ρ x,d),?_⟩
    apply (form _).trans
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hd).symm

end Schubert.Double
