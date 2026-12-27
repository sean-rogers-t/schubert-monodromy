module
public import ThreeGlobal.BranchLabelCenter
public import ThreeCover.HeightEntries
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Refining a parameter center without changing the place

On adjoining a polynomial parameter space to the place, clear
denominators over the parameter ring. Going down provides a divisorial
generalization. Its restriction to the base is forced by the original
height-one relation, so incomparability preserves the place as well.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Residual

open ThreePlane.Cover MvPolynomial

variable {K L V E I J : Type} [Field K] [Field L] [Algebra K L]
  [CommRing V] [Algebra K V] [Field E] [Algebra K E]

section

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]

theorem lift_integral {y : I → L} (hy : AlgebraicIndependent K y)
    (u : S →+* L) (hu : Function.Injective u)
    (h : MvPolynomial I K →+* A)
    (compat : ∀ p, u ((algebraMap A S) (h p)) = aeval y p)
    {z : S} (hz : IsIntegral (Algebra.adjoin K (Set.range y)) (u z)) :
    IsIntegral A z := by
  let : Algebra A L := (u.comp (algebraMap A S)).toAlgebra
  let f : S →ₐ[A] L := { toRingHom := u, commutes' := fun _ => rfl }
  apply (isIntegral_algHom_iff f hu).mp
  refine IsIntegral.map_of_comp_eq (h.comp hy.aevalEquiv.symm.toAlgHom.toRingHom)
    (RingHom.id L) ?_ hz
  apply RingHom.ext
  intro a
  change u ((algebraMap A S) (h (hy.aevalEquiv.symm a))) = a.val
  rw [compat,← hy.aevalEquiv_apply_coe,hy.aevalEquiv.apply_symm_apply]

def denominator (A : Type) [CommRing A] [Algebra A S] (P : Ideal S) (x : S) : Prop :=
  ∃ y : S, y ∉ P ∧ IsIntegral A y ∧ IsIntegral A (y*x)

variable {P : Ideal S} [hp : P.IsPrime]

theorem denominator.of_integral {x : S} (hx : IsIntegral A x) : denominator A P x :=
  ⟨1,hp.one_notMem,isIntegral_one,by rw [one_mul]; exact hx⟩

theorem denominator.add {x y : S} (a : denominator A P x) (b : denominator A P y) :
    denominator A P (x+y) := by
  obtain ⟨s,ns,hs,hx⟩ := a
  obtain ⟨t,nt,ht,hy⟩ := b
  refine ⟨s*t,hp.mul_notMem ns nt,hs.mul ht,?_⟩
  rw [show s*t*(x+y) = t*(s*x)+s*(t*y) by ring]
  exact (ht.mul hx).add (hs.mul hy)

theorem denominator.mul {x y : S} (a : denominator A P x) (b : denominator A P y) :
    denominator A P (x*y) := by
  obtain ⟨s,ns,hs,hx⟩ := a
  obtain ⟨t,nt,ht,hy⟩ := b
  refine ⟨s*t,hp.mul_notMem ns nt,hs.mul ht,?_⟩
  rw [show s*t*(x*y) = (s*x)*(t*y) by ring]
  exact hx.mul hy

theorem denominator.generated [Algebra K S] (g : Set S)
    (hc : ∀ c : K, IsIntegral A (algebraMap K S c))
    (h : ∀ x ∈ g, denominator A P x) {x : S} (hx : x ∈ Algebra.adjoin K g) :
    denominator A P x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap c => exact .of_integral (hc c)
  | add _ _ _ _ u v => exact u.add v
  | mul _ _ _ _ u v => exact u.mul v

end

theorem under_eq_of_height_one {D S : Type} [CommRing D] [IsDomain D]
    [CommRing S] [Algebra D S] {Q P : Ideal S} [P.IsPrime] [Q.IsPrime] (sub : Q ≤ P)
    (ht : (P.under D).height = 1) {f : D} (hn : f ≠ 0) (mem : f ∈ Q.under D) :
    Q.under D = P.under D := by
  by_contra h
  have lt : Q.under D < P.under D := lt_of_le_of_ne (Ideal.comap_mono sub) h
  have le := (Ideal.height_add_one_le_of_lt_of_isPrime lt).trans_eq ht
  have t : (Q.under D).height + 1 ≤ 0 + 1 := by simpa using le
  have e := Ideal.height_eq_zero_iff_eq_bot.mp (nonpos_iff_eq_zero.mp
    ((WithTop.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ by simp)).mp t))
  exact hn (show f ∈ (⊥ : Ideal D) from e ▸ mem)

variable {i : V →ₐ[K] L} {ρ : V →ₐ[K] E} {y : I → V} {x : J → L}
  {S : Subalgebra K L} {j : V →ₐ[K] S} {u : J → S}

theorem generated (gen : S ≤ Algebra.adjoin K (Set.range i ∪ Set.range x))
    (hj : ∀ z, (j z).val = i z) (hu : ∀ a, (u a).val = x a) (s : S) :
    s ∈ Algebra.adjoin K (Set.range j ∪ Set.range u) := by
  let T := Algebra.adjoin K (Set.range j ∪ Set.range u)
  have sub : Algebra.adjoin K (Set.range i ∪ Set.range x) ≤ T.map S.val := by
    apply Algebra.adjoin_le
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact ⟨j a,Algebra.subset_adjoin (.inl ⟨a,rfl⟩),hj a⟩
    exact ⟨u a,Algebra.subset_adjoin (.inr ⟨a,rfl⟩),hu a⟩
  obtain ⟨t,k,e⟩ := sub (gen s.prop)
  exact (show t = s from Subtype.ext e) ▸ k

theorem kernel_under (P : Ideal S) (over : P.comap j.toRingHom = ρ.ker) (y : I → V) :
    P.comap (aeval (R := K) (j ∘ y)).toRingHom = entryIdeal K (ρ ∘ y) := by
  ext p
  have l : aeval (j ∘ y) p = j (aeval y p) := (comp_aeval_apply y j p).symm
  have r : aeval (ρ ∘ y) p = ρ (aeval y p) := (comp_aeval_apply y ρ p).symm
  change aeval (j ∘ y) p ∈ P ↔ aeval (ρ ∘ y) p = 0
  rw [l,r]
  exact (show aeval y p ∈ P.comap j.toRingHom ↔ aeval y p ∈ ρ.ker by rw [over])

/-- The generalization preserves exactly the original contraction on V. -/
theorem refine_center [Finite J] (i : V →ₐ[K] L) (ρ : V →ₐ[K] E)
    (y : I → V) (ht : (entryIdeal K (ρ ∘ y)).height = 1)
    (hy : AlgebraicIndependent K (i ∘ y))
    (x : J → L) (hx : AlgebraicIndependent K x)
    (b : I → MvPolynomial J K) (base : aeval x ∘ b = i ∘ y)
    (frac : ∀ z : V, ∃ a c : V, IsIntegral (Algebra.adjoin K (Set.range (i ∘ y))) (i a) ∧
      IsIntegral (Algebra.adjoin K (Set.range (i ∘ y))) (i c) ∧ ρ c ≠ 0 ∧ z * c = a)
    {S : Subalgebra K L} (gen : S ≤ Algebra.adjoin K (Set.range i ∪ Set.range x))
    (j : V →ₐ[K] S) (hj : ∀ z, (j z).val = i z)
    (u : J → S) (hu : ∀ a, (u a).val = x a)
    (P : Ideal S) [P.IsPrime] (over : P.comap j.toRingHom = ρ.ker) :
    ∃ Q ≤ P, Q.IsPrime ∧ Q.comap j.toRingHom = ρ.ker ∧
      (Q.comap (aeval (R := K) u).toRingHom).height ≤ 1 := by
  let A := MvPolynomial J K
  let D := MvPolynomial I K
  let : Algebra A S := (aeval (R := K) u).toRingHom.toAlgebra
  let : Algebra D S := (aeval (R := K) (j ∘ y)).toRingHom.toAlgebra
  have evalA (p : A) : S.val (algebraMap A S p) = aeval x p := by
    change S.val (aeval u p) = aeval x p
    rw [comp_aeval_apply,show (fun a => S.val (u a)) = x from funext hu]
  have evalD (p : D) : S.val (algebraMap D S p) = aeval (i ∘ y) p := by
    change S.val (aeval (j ∘ y) p) = aeval (i ∘ y) p
    rw [comp_aeval_apply,show (fun a => S.val ((j ∘ y) a)) = i ∘ y from funext fun a => hj _]
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr (by
    intro p q e
    exact hx (by rw [← evalA,← evalA,e]))
  have equiv (p : D) : algebraMap A S (aeval (R := K) b p) = algebraMap D S p := by
    apply Subtype.val_injective
    change S.val _ = S.val _
    rw [evalA,evalD,comp_aeval_apply]
    exact congrArg (fun f => aeval f p) base
  have lifts (z : V) (e : IsIntegral (Algebra.adjoin K (Set.range (i ∘ y))) (i z)) :
      IsIntegral D (j z) ∧ IsIntegral A (j z) := by
    have k : IsIntegral (Algebra.adjoin K (Set.range (i ∘ y))) (S.val.toRingHom (j z)) :=
      (show IsIntegral (Algebra.adjoin K (Set.range (i ∘ y))) (j z).val by rw [hj]; exact e)
    exact ⟨lift_integral hy S.val.toRingHom Subtype.val_injective (RingHom.id D) evalD k,
      lift_integral hy S.val.toRingHom Subtype.val_injective (aeval (R := K) b).toRingHom
        (fun p => (congrArg S.val (equiv p)).trans (evalD p)) k⟩
  have denom (z : V) : ∃ s : S, s ∉ P ∧ IsIntegral D (s * j z) ∧ IsIntegral A s ∧
      IsIntegral A (s * j z) := by
    obtain ⟨a,c,ha,hc,nz,k⟩ := frac z
    have n : j c ∉ P := by
      change c ∉ P.comap j.toRingHom
      rw [over]
      exact nz
    refine ⟨j c,n,?_⟩
    rw [← map_mul,mul_comm,k]
    exact ⟨(lifts a ha).1,(lifts c hc).2,(lifts a ha).2⟩
  have clear (s : S) : denominator A P s := by
    apply denominator.generated _ _ _ (generated gen hj hu s)
    · intro c
      rw [← MvPolynomial.aeval_C u c]
      exact isIntegral_algebraMap (R := A) (x := C c)
    rintro _ (⟨z,rfl⟩|⟨a,rfl⟩)
    · obtain ⟨s,n,_,h,k⟩ := denom z
      exact ⟨s,n,h,k⟩
    apply denominator.of_integral
    rw [← MvPolynomial.aeval_X (R := K) u a]
    exact isIntegral_algebraMap (R := A) (x := X a)
  have ht' : (P.under D).height = 1 := (congrArg Ideal.height (kernel_under P over y)).trans ht
  have ne : P.under D ≠ ⊥ := by
    intro e
    rw [e,Ideal.height_bot] at ht'
    exact zero_ne_one ht'
  obtain ⟨f,mem,nf⟩ := (Submodule.ne_bot_iff _).mp ne
  have m : aeval (R := K) b f ∈ P.under A := by
    rw [Ideal.mem_under,equiv]
    exact mem
  obtain ⟨Q,le,hq,mq,htQ⟩ := divisorial_center P clear m
  have mq' : f ∈ Q.under D := by
    rw [Ideal.mem_under,← equiv]
    exact mq
  have e := under_eq_of_height_one le ht' nf mq'
  refine ⟨Q,le,hq,?_,htQ⟩
  rw [← over]
  apply le_antisymm (Ideal.comap_mono le)
  intro z hz
  obtain ⟨s,n,h,_⟩ := denom z
  exact mem_of_fraction le e h n hz

end ThreePlane.Exchange.Residual
