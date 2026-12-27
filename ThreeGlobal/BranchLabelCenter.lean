module
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Divisorial centers after adjoining fractions of integral elements

Going down first produces a prime in the integral closure. Extending
that prime by clearing denominators recovers a prime in the larger
ring below the prescribed center. Incomparability over a second base
then preserves membership of elements integral up to a denominator.
-/

@[expose] public section

namespace ThreePlane.Exchange.Residual

variable {A S R D : Type*} [CommRing A] [CommRing S] [CommRing R] [CommRing D]

theorem extend_center (i : R →+* S) (inj : Function.Injective i)
    (P : Ideal S) [hp : P.IsPrime] (q : Ideal R) [hq : q.IsPrime]
    (sub : q ≤ P.comap i)
    (frac : ∀ x : S, ∃ a b : R, i b ∉ P ∧ i b * x = i a) :
    ∃ Q : Ideal S, Q ≤ P ∧ Q.IsPrime ∧ Q.comap i = q := by
  let Q : Ideal S :=
    { carrier := {x | ∃ a b : R, a ∈ q ∧ i b ∉ P ∧ i b * x = i a}
      zero_mem' := ⟨0,1,q.zero_mem,by rw [map_one]; exact hp.one_notMem,
        by rw [map_zero,mul_zero]⟩
      add_mem' := by
        rintro x y ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,k⟩
        refine ⟨d*a+b*c,b*d,q.add_mem (q.mul_mem_left d ha) (q.mul_mem_left b hc),
          by rw [map_mul]; exact hp.mul_notMem hb hd,?_⟩
        rw [map_add,map_mul,map_mul,map_mul,← e,← k]
        ring
      smul_mem' := by
        rintro x y ⟨a,b,ha,hb,e⟩
        obtain ⟨c,d,hd,k⟩ := frac x
        refine ⟨c*a,d*b,q.mul_mem_left c ha,by rw [map_mul]; exact hp.mul_notMem hd hb,?_⟩
        rw [smul_eq_mul,map_mul,map_mul,← k,← e]
        ring }
  have le : Q ≤ P := by
    rintro x ⟨a,b,ha,hb,e⟩
    have h : i b * x ∈ P := e.symm ▸ (show i a ∈ P from sub ha)
    exact (hp.mem_or_mem h).resolve_left hb
  refine ⟨Q,le,⟨ne_top_of_le_ne_top hp.ne_top le,?_⟩,?_⟩
  · rintro x y ⟨a,b,ha,hb,e⟩
    obtain ⟨c,d,hd,k⟩ := frac x
    obtain ⟨u,v,hv,l⟩ := frac y
    have he : b * (c*u) = a * (d*v) := by
      apply inj
      rw [map_mul,map_mul,map_mul,map_mul,← k,← l,← e]
      ring
    have g : b * (c*u) ∈ q := he.symm ▸ q.mul_mem_right (d*v) ha
    rcases hq.mem_or_mem ((hq.mem_or_mem g).resolve_left (fun h => hb (sub h))) with h|h
    · exact .inl ⟨c,d,h,hd,k⟩
    exact .inr ⟨u,v,h,hv,l⟩
  apply le_antisymm
  · rintro r ⟨a,b,ha,hb,e⟩
    have h : b*r = a := inj ((map_mul i b r).trans e)
    exact (hq.mem_or_mem (h.symm ▸ ha : b*r ∈ q)).resolve_left (fun k => hb (sub k))
  intro x hx
  exact ⟨x,1,hx,by rw [map_one]; exact hp.one_notMem,by rw [map_one,one_mul]⟩

variable [Algebra A S] {P Q : Ideal S}

/-- No finiteness of the integral extension is required. -/
theorem lift_center [IsDomain S] [FaithfulSMul A S] [IsIntegrallyClosed A]
    (P : Ideal S) [P.IsPrime]
    (frac : ∀ x : S, ∃ y : S, y ∉ P ∧ IsIntegral A y ∧ IsIntegral A (y*x))
    (p : Ideal A) [p.IsPrime] (le : p ≤ P.under A) :
    ∃ Q : Ideal S, Q ≤ P ∧ Q.IsPrime ∧ Q.under A = p := by
  let C := integralClosure A S
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A _).mpr
    (fun u v h => FaithfulSMul.algebraMap_injective A S (congrArg Subtype.val h))
  have h : p ≤ (P.under C).under A := by rw [Ideal.under_under]; exact le
  obtain ⟨q,sub,_,ov⟩ := Ideal.exists_ideal_le_liesOver_of_le (P.under C) h
  have den (x : S) : ∃ a b : C, algebraMap C S b ∉ P ∧ algebraMap C S b * x = algebraMap C S a := by
    obtain ⟨y,ny,hy,hx⟩ := frac x
    exact ⟨⟨y*x,hx⟩,⟨y,hy⟩,ny,rfl⟩
  obtain ⟨Q,leQ,hQ,e⟩ := extend_center (algebraMap C S) Subtype.val_injective P q sub den
  refine ⟨Q,leQ,hQ,?_⟩
  change Q.under C = q at e
  rw [← Ideal.under_under (B := C),e,← q.over_def p]

theorem divisorial_center [IsDomain S] [FaithfulSMul A S] [IsIntegrallyClosed A]
    [IsNoetherianRing A] (P : Ideal S) [P.IsPrime]
    (frac : ∀ x : S, ∃ y : S, y ∉ P ∧ IsIntegral A y ∧ IsIntegral A (y*x))
    {f : A} (mem : f ∈ P.under A) :
    ∃ Q : Ideal S, Q ≤ P ∧ Q.IsPrime ∧ f ∈ Q.under A ∧ (Q.under A).height ≤ 1 := by
  obtain ⟨p,hp,h⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  have := hp.1.1
  obtain ⟨Q,l,q,e⟩ := lift_center P frac p h
  refine ⟨Q,l,q,?_⟩
  rw [e]
  exact ⟨(Ideal.span_singleton_le_iff_mem _).mp hp.1.2,
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp⟩

section Trait

variable [Algebra D S] [Q.IsPrime]

theorem mem_of_integral (sub : Q ≤ P) (same : Q.under D = P.under D)
    {x : S} (h : IsIntegral D x) (mem : x ∈ P) : x ∈ Q := by
  by_contra n
  exact (Ideal.under_lt_under_of_integral_mem_sdiff sub ⟨mem,n⟩ h).ne same

theorem mem_of_fraction (sub : Q ≤ P) (same : Q.under D = P.under D)
    {x y : S} (h : IsIntegral D (y*x)) (ny : y ∉ P) (mem : x ∈ P) : x ∈ Q := by
  have m := mem_of_integral sub same h (P.mul_mem_left y mem)
  exact ((inferInstance : Q.IsPrime).mem_or_mem m).resolve_left (fun k => ny (sub k))

theorem trait_same [IsDomain D] [Ring.KrullDimLE 1 D] [P.IsPrime]
    (sub : Q ≤ P) {f : D} (ne : f ≠ 0) (mem : f ∈ Q.under D) :
    Q.under D = P.under D := by
  have k : Q.under D ≠ ⊥ := fun e => ne (show f ∈ (⊥ : Ideal D) from e ▸ mem)
  exact ((Ideal.IsPrime.under D Q).isMaximal_of_ne_bot k).eq_of_le
    (Ideal.IsPrime.under D P).ne_top (Ideal.comap_mono sub)

theorem trait_mem [IsDomain D] [Ring.KrullDimLE 1 D] [P.IsPrime]
    (sub : Q ≤ P) {f : D} (ne : f ≠ 0) (mem : f ∈ Q.under D)
    {x : S} (frac : ∃ y : S, y ∉ P ∧ IsIntegral D (y*x)) :
    x ∈ Q ↔ x ∈ P := by
  obtain ⟨y,ny,h⟩ := frac
  exact ⟨fun e => sub e,mem_of_fraction sub (trait_same sub ne mem) h ny⟩

theorem trait_contract [IsDomain D] [Ring.KrullDimLE 1 D] [P.IsPrime]
    (sub : Q ≤ P) {f : D} (ne : f ≠ 0) (mem : f ∈ Q.under D)
    (u : R →+* S) (frac : ∀ x : R, ∃ y : S, y ∉ P ∧ IsIntegral D (y*u x)) :
    Q.comap u = P.comap u := by
  ext x
  exact trait_mem sub ne mem (frac x)

end Trait

end ThreePlane.Exchange.Residual
