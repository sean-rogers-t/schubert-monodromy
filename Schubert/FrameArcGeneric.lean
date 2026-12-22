module

public import Schubert.FrameArcEven

@[expose] public section

/-! # A transposition pair over an algebraically generic input -/

noncomputable section
namespace Schubert.FrameArc
open FrameMap Augmented MvPolynomial Jet Matrix

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K]
    [Fintype α] [Fintype β] {a : ι → ℕ} {z v : SFrame K α β a}

structure Direction (k : Type*) [Field k] [Algebra k K] (z v : SFrame K α β a) : Prop where
  zero : differential z v = 0
  graph : v.1.1 ≠ 0
  transverse : ∃ f : MvPolynomial (SrcIdx α β a) k, aeval (entries z) f = 0 ∧
    evalK (entries z) (diff (entries v) (MvPolynomial.map (algebraMap k K) f)) ≠ 0

theorem direction [Fintype ι] [DecidableEq ι] [DecidableEq β] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} (h : Survives k e z) : ∃ v, Direction k z v := by
  classical
  obtain ⟨f,hf⟩ := h.prime.equation
  obtain ⟨v,hv,df⟩ := Descent.source_direction h f hf
  refine ⟨v,hv,?_,f,(hf f).mpr (dvd_refl _),df⟩
  intro hD
  obtain ⟨C,hv',B,rel⟩ := kernel_formula hv
  have mark : v.1.2 = 0 := by
    funext i
    apply Intrinsic.tail_inj h i
    simpa [hD] using rel i
  have up : v.2.1 = 0 := funext fun i => by simp [hv',mark]
  have low : v.2.2.2 = 0 := funext fun i => by simp [B,hD]
  have z0 : v = 0 := Prod.ext (Prod.ext hD mark) (Prod.ext up (Prod.ext C low))
  apply df
  have de : diff (entries v) = 0 := by
    rw [z0,map_zero,← sub_self (0 : SrcIdx α β a → K),diff_sub,sub_self]
  rw [de,zero_apply,map_zero]

variable [Algebra K E]

def lift (z v : SFrame K α β a) (t : E) : SFrame E α β a :=
  mapSource E z + t • mapSource E v

theorem Direction.base {E : Type*} [Field E] [Algebra K E] (d : Direction k z v) :
    differential (mapSource E z) (mapSource E v) = 0 := by
  rw [map_differential,d.zero,← targetLinear_apply,map_zero]

theorem Direction.expansion (d : Direction k z v) (t : E) :
    forget (lift z v t) = mapTarget E (forget z) + t^2 • quadratic (mapSource E z) (mapSource E v) :=
  (even d.base t).trans (by rw [map_forget])

theorem Direction.paired (d : Direction k z v) (t : E) :
    forget (lift z v t) = forget (lift z v (-t)) := FrameArc.paired d.base t

theorem Direction.injective (d : Direction k z v) :
    Function.Injective (fun t : E => (lift z v t).1.1) := by
  have ne : (mapSource E v).1.1 ≠ 0 := by
    intro h
    apply d.graph
    apply Matrix.ext
    intro i j
    apply (algebraMap K E).injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun M => M i j) h
  intro t s he
  exact smul_left_injective E ne (add_left_cancel
    (show (mapSource E z).1.1 + t • (mapSource E v).1.1 =
      (mapSource E z).1.1 + s • (mapSource E v).1.1 from he))

theorem Direction.distinct [CharZero E] (d : Direction k z v) {t : E} (ht : t ≠ 0) :
    (lift z v t).1.1 ≠ (lift z v (-t)).1.1 := by
  intro e
  have h : t = -t := d.injective e
  exact (mul_ne_zero two_ne_zero ht) (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)

variable [Algebra k E] [IsScalarTower k K E]

omit [Fintype α] in
theorem entries_extension (E : Type*) [Field E] [Algebra K E] (w : SFrame K α β a) :
    entries (mapSource E w) = algebraMap K E ∘ entries w := by
  funext i
  rcases i with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

theorem Direction.source (d : Direction k z v) (h : Derivative.GenericDivisor k (entries z))
    {t : E} (ht : Transcendental K t) : AlgebraicIndependent k (entries (lift z v t)) := by
  obtain ⟨f,hf,df⟩ := d.transverse
  rw [lift,map_add,map_smul,entries_extension,entries_extension]
  exact independent h f hf df ht

theorem Direction.target [Fintype ι] [DecidableEq ι] [DecidableEq β] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} (d : Direction k z v) (h : Survives k e z)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    {t : E} (ht : Transcendental K t) : AlgebraicIndependent k (values (lift z v t)) := by
  let : CharZero k := ⟨fun m n hmn => Nat.cast_injective (R:=K) (by
    simpa only [map_natCast] using congrArg (algebraMap k K) hmn)⟩
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨w,-,-,-,hw⟩ := Witness.exists_transverse k α β a hk hm h.sizes h.total
  exact generic_values e w hw.1 _ (d.source h.prime ht)

end Schubert.FrameArc
