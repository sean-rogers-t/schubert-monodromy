module

public import Schubert.SpreadDoubleSections

@[expose] public section

/-! # Recovering the maximal ideal by comparison modulo the parameter -/

noncomputable section
namespace Schubert.SpreadDouble
open IsLocalRing AlgebraicGeometry CategoryTheory Stalk FiberStalk

variable {A B R L : Type*} [CommRing A] [CommRing B] [CommRing R] [CommRing L]

theorem finite_generators (g : B →+* A) (h : g.FiniteType) :
    ∃ t : Finset A, ∀ (R : Type*) [CommRing R] (p q : A →+* R),
      p.comp g = q.comp g → (∀ x ∈ t, p x = q x) → p = q := by
  let := g.toAlgebra
  have : Algebra.FiniteType B A := h
  obtain ⟨t,ht⟩ := this.out
  refine ⟨t,fun R _ p q base agree => RingHom.ext fun x => ?_⟩
  have mem : x ∈ Algebra.adjoin B (t : Set A) := by rw [ht]; exact Algebra.mem_top
  induction mem using Algebra.adjoin_induction with
  | mem y hy => exact agree y hy
  | algebraMap b => exact RingHom.congr_fun base b
  | add y z _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | mul y z _ _ h₁ h₂ => rw [map_mul,map_mul,h₁,h₂]

theorem separate_section (g : B →+* A) (ψ : A →+* L) {a u : A}
    (p q : L →+* R) (hp : p (ψ a) = 0) (hq : q (ψ a) = 0)
    (base : ∀ b, p (ψ (g b)) = q (ψ (g b)))
    {b s : B} {c d : A} (hc : IsUnit (ψ c)) (hs : IsUnit (ψ (g s)))
    (eq : c * (g s * u - g b) = a*d) : p (ψ u) = q (ψ u) := by
  have rel (v : L →+* R) (hv : v (ψ a) = 0) : v (ψ (g s)) * v (ψ u) = v (ψ (g b)) := by
    have he := congrArg (fun x => v (ψ x)) eq
    simp only [map_mul,map_sub,hv,zero_mul] at he
    rw [← sub_eq_zero]
    exact (hc.map v).mul_right_inj.mp (he.trans (mul_zero _).symm)
  apply (hs.map p).mul_right_inj.mp
  rw [rel p hp,base,base,rel q hq]

universe u
variable {K : Type u} [Field K] {X Y X' Y' : Scheme.{u}}
    (x : Spec ↧K ⟶ X') (f' : X' ⟶ Y')

theorem maximal_le (base' : Y' ⟶ Spec ↧K) (hx : (x ≫ f') ≫ base' = 𝟙 _)
    (a : ring x) (ha : a ∈ maximalIdeal (ring x))
    (sep : ∀ {R : Type u} [CommRing R] (p q : ring x →+* R),
      p.comp (localMap x f') = q.comp (localMap x f') → p a = 0 → q a = 0 → p = q) :
    maximalIdeal (ring x) ≤ kerFiber x f' ⊔ Ideal.span {a} := by
  let I := kerFiber x f' ⊔ Ideal.span {a}
  let p := Ideal.Quotient.mk I
  obtain ⟨s,hs⟩ := split_res (x ≫ f') base' hx
  let m := localMap x f'
  let q := p.comp ((m.comp s).comp (res x))
  have p0 : p a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((le_sup_right : Ideal.span {a} ≤ I) (Ideal.subset_span (Set.mem_singleton _)))
  have q0 (b : ring x) (hb : b ∈ maximalIdeal (ring x)) : q b = 0 := by
    simp only [q,RingHom.comp_apply,(res_mem_iff x b).mpr hb,map_zero]
  have pq : p.comp m = q.comp m := by
    apply RingHom.ext
    intro b
    have ht : b - s (res (x ≫ f') b) ∈ maximalIdeal (ring (x ≫ f')) := by
      rw [← res_mem_iff,map_sub,show res (x ≫ f') (s _) = _ from RingHom.congr_fun hs _,
        RingHom.id_apply,sub_self]
    have hm : res x (m b) = res (x ≫ f') b := RingHom.congr_fun (res_eq x f') b
    change p (m b) = p (m (s (res x (m b))))
    rw [hm]
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact (le_sup_left : kerFiber x f' ≤ I) (Ideal.mem_map_of_mem m ht)
  intro b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change p b = 0
  exact (RingHom.congr_fun (sep p q pq p0 (q0 a ha)) b).trans (q0 _ hb)

end Schubert.SpreadDouble
