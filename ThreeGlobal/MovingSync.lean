module

public import ThreeGlobal.OrbitFiber
public import ThreeGlobal.MovingWeights
public import ThreeGlobal.MovingTrace
public import ThreeGlobal.MovingValuation

/-!
# Synchronization of all two-element inertia orbits at one place

An unramified residue unit cannot acquire a minus sign. Compare powers
of two differences of colliding embeddings, cancelling all vanishing
factors *before* reducing. This forces the same sign on both differences.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Moving

open ThreePlane.Place ThreePlane.Cover
open scoped TensorProduct

variable {R S F E L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Field E] [Field L] [CharZero L] [Algebra R L]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    {ψ : integralClosure R E →ₐ[R] L} {σ τ : E ≃ₐ[F] E}

private theorem unit_sign (hi : Inertial ψ σ)
    {x y a b : integralClosure R E} (hx : x ≠ 0) (ha : ψ a ≠ 0) (hb : ψ b ≠ 0)
    (eq : x * a = y * b) (neg : onIntegral σ x = -x) (fix : onIntegral σ y = y) :
    False := by
  have e := congrArg (onIntegral σ (R := R)) eq
  rw [map_mul, map_mul, neg, fix] at e
  have hu : -(onIntegral σ a) * b = a * onIntegral σ b := by
    apply mul_left_cancel₀ hx
    calc
      x * (-(onIntegral σ a) * b) = (-x * onIntegral σ a) * b := by ring
      _ = y * b * onIntegral σ b := by rw [e]; ring
      _ = x * (a * onIntegral σ b) := by rw [← eq, mul_assoc]
  have bad := congrArg ψ hu
  rw [map_mul, map_mul, map_neg, hi a (onIntegral σ a) rfl, hi b (onIntegral σ b) rfl, neg_mul] at bad
  exact (mul_ne_zero ha hb) (neg_eq_self.mp bad)

private theorem impossible_signs
    {x y : integralClosure R E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hi : Inertial ψ σ) (hj : Inertial ψ τ)
    (hs : onIntegral σ x = -x) (hs' : onIntegral σ y = y)
    (ht : onIntegral τ x = x ∨ onIntegral τ x = -x) (ht' : onIntegral τ y = -y)
    (h : ∃ (i j : ℕ) (a b : integralClosure R E), (Odd i ∨ Odd j) ∧
      ψ a ≠ 0 ∧ ψ b ≠ 0 ∧ x^i * a = y^j * b) : False := by
  obtain ⟨i,j,a,b,odd,ha,hb,eq⟩ := h
  have even : Even i := by
    by_contra ne
    have ho := Nat.not_even_iff_odd.mp ne
    exact unit_sign hi (pow_ne_zero i hx) ha hb eq
      (by rw [map_pow, hs, ho.neg_pow]) (by rw [map_pow, hs'])
  have hj' := odd.resolve_left (Nat.not_odd_iff_even.mpr even)
  exact unit_sign hj (pow_ne_zero j hy) hb ha eq.symm
    (by rw [map_pow, ht', hj'.neg_pow])
    (by rw [map_pow]; rcases ht with e | e <;> rw [e]; exact even.neg_pow x)

variable [IsDomain R] [IsFractionRing R F] [CharZero F] [IsAlgClosure F E]
    [Module.Finite R S] [Module.Free R S] [IsDomain S] [FaithfulSMul R S]

include F in
/-- Each point of the special algebra has at most two generic antecedents. -/
theorem at_most_two {b m : ℕ}
    (e : (L ⊗[R] S) ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (ψ : integralClosure R E →ₐ[R] L) (π : S →ₐ[R] L) :
    Nat.card {f : S →ₐ[R] E // reduce ψ f = π} ≤ 2 := by
  classical
  have : Finite (S →ₐ[R] E) :=
    Nat.finite_of_card_ne_zero (by
      rw [Schubert.Inertia.card R S F E]
      exact Module.finrank_pos.ne')
  let := Fintype.ofFinite (S →ₐ[R] E)
  let c := AlgHom.liftEquiv R L S L
  have h := weight_le_two e (fun f : S →ₐ[R] E => c (reduce ψ f))
    (trace_eq_sum_reduce (F := F) ψ) (c π)
  simpa only [c.injective.eq_iff] using h

private theorem two_options {A B : Type} [Finite A] {q : A → B}
    (bound : ∀ y, Nat.card {x // q x = y} ≤ 2)
    {a b c : A} (ne : a ≠ b) (eq : q a = q b) (h : q a = q c) : c = a ∨ c = b := by
  classical
  by_contra! hn
  let := Fintype.ofFinite {x // q x = q a}
  have bad := bound (q a)
  rw [Nat.card_eq_fintype_card] at bad
  exact bad.not_gt (Fintype.two_lt_card_iff.mpr ⟨⟨a,rfl⟩,⟨b,eq.symm⟩,⟨c,h.symm⟩,
    fun he => ne (congrArg Subtype.val he), fun he => hn.1 (congrArg Subtype.val he.symm),
    fun he => hn.2 (congrArg Subtype.val he.symm)⟩)

omit [CharZero L] [IsDomain R] [IsFractionRing R F] [CharZero F] [IsAlgClosure F E]
    [Module.Free R S] [IsDomain S] [FaithfulSMul R S] in
private theorem pair_sign
    {q : (S →ₐ[R] E) → (S →ₐ[R] L)} [Finite (S →ₐ[R] E)]
    (bound : ∀ y, Nat.card {x // q x = y} ≤ 2)
    {f g : S →ₐ[R] E} (ne : f ≠ g) (eq : q f = q g)
    (inv : ∀ u, q (genericAction R S F E σ u) = q u) (s : S) :
    let x := integralLift f s - integralLift g s
    (genericAction R S F E σ f = f ∧ onIntegral σ x = x) ∨
    (genericAction R S F E σ f = g ∧ onIntegral σ x = -x) := by
  dsimp only
  have one := two_options bound ne eq (inv f).symm
  have two := two_options bound ne eq (eq.trans (inv g).symm)
  have diff := (genericAction R S F E σ).injective.ne ne
  rcases one with hf | hf <;> rcases two with hg | hg
  · exact (diff (hf.trans hg.symm)).elim
  · left
    refine ⟨hf, ?_⟩
    rw [map_sub]
    change integralLift (genericAction R S F E σ f) s -
      integralLift (genericAction R S F E σ g) s = _
    rw [hf,hg]
  · right
    refine ⟨hf, ?_⟩
    rw [map_sub]
    change integralLift (genericAction R S F E σ f) s -
      integralLift (genericAction R S F E σ g) s = _
    rw [hf,hg,neg_sub]
  · exact (diff (hf.trans hg.symm)).elim

variable [IsIntegrallyClosed S] [IsDiscreteValuationRing R]

/-- A nontrivial inertia permutation exchanges each pair, with no
independent choices of signs at the same divisor. -/
theorem synchronized {b m : ℕ}
    (e : (L ⊗[R] S) ≃ₐ[L] ((Fin b → DualNumber L) × (Fin m → L)))
    (hi : Inertial ψ σ) (ne : genericAction R S F E σ ≠ 1)
    (u v : S →ₐ[R] E) :
    reduce ψ u = reduce ψ v ↔ u = v ∨ genericAction R S F E σ u = v := by
  have : Finite (S →ₐ[R] E) := Nat.finite_of_card_ne_zero (by
    rw [Schubert.Inertia.card R S F E]
    exact Module.finrank_pos.ne')
  have bound := at_most_two (F := F) e ψ
  have inv := reduce_inertial (S := S) hi
  constructor
  · intro eq
    by_cases huv : u = v
    · exact .inl huv
    right
    by_contra no
    obtain ⟨f,hf⟩ := not_forall.mp (show ¬ ∀ f, genericAction R S F E σ f = f from
      fun h => ne (Equiv.Perm.ext h))
    let g := genericAction R S F E σ f
    have nfg : f ≠ g := Ne.symm hf
    have same : reduce ψ f = reduce ψ g := (inv f).symm
    obtain ⟨s,hs⟩ := DFunLike.ne_iff.mp nfg
    obtain ⟨r,hr⟩ := DFunLike.ne_iff.mp huv
    let x := integralLift f s - integralLift g s
    let y := integralLift u r - integralLift v r
    have hx : x ≠ 0 := sub_ne_zero.mpr (fun h => hs (congrArg Subtype.val h))
    have hy : y ≠ 0 := sub_ne_zero.mpr (fun h => hr (congrArg Subtype.val h))
    have hx' : ψ x = 0 := (map_sub ψ _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun same s))
    have hy' : ψ y = 0 := (map_sub ψ _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun eq r))
    obtain ⟨τ,hτ,ht⟩ := (reduce_eq_iff (F := F) ψ u v).mp eq
    have inv' := reduce_inertial (S := S) hτ
    have h1 := ((pair_sign bound nfg same inv s).resolve_left (fun h => hf h.1)).2
    have h2 := ((pair_sign bound huv eq inv r).resolve_right (fun h => no h.1)).2
    have h3 := (pair_sign bound nfg same inv' s).imp And.right And.right
    have h4 := ((pair_sign bound huv eq inv' r).resolve_left
      (fun h => huv (h.1.symm.trans ht))).2
    exact impossible_signs hx hy hi hτ h1 h2 h3 h4 (compare_powers (F := F) ψ x y hx hy hx' hy')
  · rintro (rfl | rfl)
    · rfl
    · exact (inv u).symm

end ThreePlane.Moving
