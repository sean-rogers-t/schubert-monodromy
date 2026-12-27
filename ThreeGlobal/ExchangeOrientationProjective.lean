module

public import ThreeGlobal.ExchangeOrientationChain
public import ThreeGlobal.ExchangeOrientationAbsolute

/-!
# Universal identities for the two marked comparisons

The implication is already polynomial. Two evaluations agreeing on
the retained slots give proportional vectors in the sense of the
vanishing of all 2-by-2 minors. Neither one is assumed nonzero.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open Branch MvPolynomial ThreePlane.Cover

variable {K L S T I J : Type} [Field K] [Field L] [Algebra K L]
  {a : S → L} {y : T → L} {x : I → L} {A : Set S}

variable {E : Type} [CommRing E] [Algebra K E] {r s : S → E}

theorem universal_cross [CharZero K] {p q : MvPolynomial S K}
    (h : ∀ i ∈ A, pderiv i p * q = pderiv i q * p)
    (same : ∀ i ∉ A, r i = s i) : aeval r p * aeval s q = aeval s p * aeval r q := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨u,v,w,_,rfl,rfl,free⟩ := reduce_ratios hq h
  have eq (p : MvPolynomial S K) (h : ∀ i ∈ A, i ∉ p.vars) :
      aeval r p = aeval s p :=
    eval₂Hom_congr' (f₁ := algebraMap K E) (g₁ := r) (g₂ := s) (p₁ := p)
      rfl (fun i hi _ => same i (fun mem => h i mem hi)) rfl
  simp only [map_mul,eq u (fun i hi => (free i hi).1),eq v (fun i hi => (free i hi).2)]
  ring

variable (e : J ≃ I ⊕ T) (u : I → MvPolynomial S K) {p : MvPolynomial J K}

/-- Either a regular chart inclusion or a prime over the entire
closed field suffices for the same specialization argument. -/
theorem over_mark [CharZero K] [IsAlgClosed L] (h : aeval a ∘ u = x)
    (rel : entryIdeal K (Sum.elim x y ∘ e) = Ideal.span {p})
    (nz : plug K e x p ≠ 0)
    (regular : Prime (plug K e x p) ∨
      (coordField K x ≤ coordField K a ∧
       ∀ z ∈ coordField K a, IsAlgebraic (coordField K x) z → z ∈ coordField K x)) :
    Irreducible (map (chart K a) (separate e u p)) := by
  rcases regular with hp|⟨le,desc⟩
  · apply irreducible_of_map (coordField K a).val.toRingHom
    rw [separate_val e u p h]
    exact hp.irreducible
  obtain ⟨f,hf⟩ := lifted (x := x) e p
  have nf : f ≠ 0 := fun z => nz (by rw [← hf,z,map_zero])
  have pf : Prime f := (Ideal.span_singleton_prime nf).mp (by
    rw [← relative_ideal e rel hf]; exact RingHom.ker_isPrime _)
  have v : map (chart K a) (separate e u p) =
      map (IntermediateField.inclusion le).toRingHom f := by
    apply map_injective (coordField K a).val.toRingHom (coordField K a).val.injective
    rw [separate_val e u p h,map_map]
    exact hf.symm
  rw [v]
  exact irreducible le desc pf.irreducible

/-- The gradient at one collision implies polynomial identities at
arbitrary pairs of markings. The discarded slots are exactly A. -/
theorem projective [Fintype J] [CharZero K] [IsAlgClosed L]
    (ha : AlgebraicIndependent K a) (h : aeval a ∘ u = x)
    (rel : entryIdeal K (Sum.elim x y ∘ e) = Ideal.span {p})
    (nz : plug K e x p ≠ 0)
    (regular : Prime (plug K e x p) ∨
      (coordField K x ≤ coordField K a ∧
       ∀ z ∈ coordField K a, IsAlgebraic (coordField K x) z → z ∈ coordField K x))
    (ht : (entryIdeal (coordField K a) y).height ≤ 1)
    (vanish : ∀ i ∈ A, Incidence.gradient (Sum.elim x y ∘ e) p
      (Sum.elim (fun k => aeval a (pderiv i (u k))) 0 ∘ e) = 0)
    (same : ∀ i ∉ A, r i = s i) (d f : T →₀ ℕ) :
    aeval r ((separate e u p).coeff d) * aeval s ((separate e u p).coeff f) =
      aeval s ((separate e u p).coeff d) * aeval r ((separate e u p).coeff f) := by
  have hp := over_mark e u h rel nz regular
  have ev : aeval y (map (chart K a) (separate e u p)) = 0 := by
    rw [separate_eval e u p h]
    exact show p ∈ entryIdeal K (Sum.elim x y ∘ e) by
      rw [rel,Ideal.mem_span_singleton]
  apply universal_cross _ same
  intro i hi
  apply cross ha _ (marked_ideal ht hp ev) hp.ne_zero
  rw [separate_chain i e u p h (v := fun k => aeval a (pderiv i (u k))) (fun _ => rfl)]
  exact vanish i hi

end ThreePlane.Exchange.CutField
