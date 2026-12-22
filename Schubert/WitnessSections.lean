module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.Algebra.Algebra.Prod
public import Schubert.WitnessNewton

@[expose] public section

/-! # Testing formal étaleness using sections of square-zero extensions

To lift a map into B/I, pull the quotient back to the source algebra.
The resulting surjection still has square-zero kernel. When the source
is local, this permits a proof entirely over local test rings.
-/

namespace Schubert.Witness
universe u
variable {T A : Type u} [CommRing T] [CommRing A] [Algebra T A]

theorem formal_of_sections
    (sections : ∀ (C : Type u) [CommRing C] [Algebra T C] (π : C →ₐ[T] A),
      Function.Surjective π → RingHom.ker π.toRingHom ^ 2 = ⊥ →
        ∃! s : A →ₐ[T] C, ∀ x, π (s x) = x) : Algebra.FormallyEtale T A := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ I hI
  let q := Ideal.Quotient.mkₐ T I
  have lift (f : A →ₐ[T] B ⧸ I) : ∃! g : A →ₐ[T] B, q.comp g = f := by
    let P := AlgHom.equalizer (f.comp (AlgHom.fst T A B)) (q.comp (AlgHom.snd T A B))
    let π := (AlgHom.fst T A B).comp P.val
    let σ := (AlgHom.snd T A B).comp P.val
    have eq (v : P) : f (π v) = q (σ v) := v.property
    have onto : Function.Surjective π := by
      intro a
      obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f a)
      exact ⟨⟨(a,b),hb.symm⟩,rfl⟩
    have nil : RingHom.ker π.toRingHom ^ 2 = ⊥ := by
      have mem (v : P) (hv : v ∈ RingHom.ker π.toRingHom) : σ v ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (σ v) = 0
        rw [← eq, show π v = 0 from hv,map_zero]
      rw [pow_two]
      apply bot_unique
      apply Ideal.mul_le.mpr
      intro v hv w hw
      apply Ideal.mem_bot.mpr
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change π v * π w = 0
        rw [show π v = 0 from hv,zero_mul]
      · have h := Ideal.mul_mem_mul (mem v hv) (mem w hw)
        rw [← pow_two,hI] at h
        exact Ideal.mem_bot.mp h
    obtain ⟨s,hs,uniq⟩ := sections P π onto nil
    refine ⟨σ.comp s, ?_, ?_⟩
    · apply AlgHom.ext
      intro x
      exact (eq (s x)).symm.trans (congrArg f (hs x))
    · intro g hg
      let t := ((AlgHom.id T A).prod g).codRestrict P
        (fun x => (DFunLike.congr_fun hg x).symm)
      have ht := uniq t (fun _ => rfl)
      exact (show g = σ.comp t from rfl).trans (congrArg σ.comp ht)
  exact ⟨fun {g h} e => (lift (q.comp h)).unique e rfl, fun f => (lift f).exists⟩

/-- To produce sections for the localization at a prime, lifting just
the original algebra map suffices. Every denominator stays invertible. -/
theorem etaleAt_of_lift (P : Ideal A) [P.IsPrime]
    (lift : ∀ (C : Type u) [CommRing C] [Algebra T C]
      (π : C →ₐ[T] Localization.AtPrime P),
      Function.Surjective π → RingHom.ker π.toRingHom ^ 2 = ⊥ →
        ∃! s : A →ₐ[T] C, ∀ x, π (s x) = algebraMap A (Localization.AtPrime P) x) :
    Algebra.IsEtaleAt T P := by
  let L := Localization.AtPrime P
  apply formal_of_sections
  intro C _ _ π onto nil
  obtain ⟨s,hs,uniq⟩ := lift C π onto nil
  have unit (r : P.primeCompl) : IsUnit (s r) := by
    apply unit_of_reduction π.toRingHom onto ⟨2,nil⟩
    change IsUnit (π (s r))
    rw [hs]
    exact IsLocalization.map_units L r
  let t : L →ₐ[T] C := IsLocalization.liftAlgHom (f := s) unit
  have ht (x : A) : t (algebraMap A L x) = s x :=
    IsLocalization.lift_eq (g := s.toRingHom) unit x
  refine ⟨t, ?_, ?_⟩
  · have eq : (π.comp t).toRingHom = RingHom.id L := by
      apply IsLocalization.ringHom_ext P.primeCompl
      exact RingHom.ext fun x => (congrArg π (ht x)).trans (hs x)
    exact DFunLike.congr_fun eq
  · intro w hw
    have eq := uniq (w.comp (IsScalarTower.toAlgHom T A L)) (fun x => hw _)
    have e : w.toRingHom = t.toRingHom := by
      apply IsLocalization.ringHom_ext P.primeCompl
      exact RingHom.ext fun x => (DFunLike.congr_fun eq x).trans (ht x).symm
    exact AlgHom.ext fun x => RingHom.congr_fun e x

end Schubert.Witness
