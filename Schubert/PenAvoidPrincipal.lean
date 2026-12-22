module

public import Schubert.FoldHeight
public import Schubert.PenAvoidBasic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-! # A pencil with independent coefficients

A tuple recovered from one additional coordinate imposes a height
bound. For an affine pencil, the additional coordinate is the scalar
parameter. Dropping the unused coordinates preserves principality.
-/

noncomputable section
namespace Schubert.PenAvoid
open MvPolynomial Elimination IntermediateField

universe u
variable {k K τ J : Type u} {σ : Type*} [Field k] [Field K] [Algebra k K]

theorem vars_subset_range_of_dvd_rename (e : σ → τ) (he : Function.Injective e)
    {p : MvPolynomial σ k} {f : MvPolynomial τ k} (hp0 : p ≠ 0) (hp : f ∣ rename e p) :
    (f.vars : Set τ) ⊆ Set.range e := by
  classical
  obtain ⟨g,hg⟩ := hp
  have hn : rename e p ≠ 0 := fun eq => hp0
    (rename_injective e he (eq.trans (map_zero _).symm))
  have hs : (f.vars : Set τ) ⊆ Set.range e := by
    intro i h
    have hm : i ∈ (rename e p).vars := by
      rw [hg] at hn ⊢
      rw [mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_eq (left_ne_zero_of_mul hn)
        (right_ne_zero_of_mul hn)]
      exact Nat.ne_of_gt (Nat.add_pos_left
        (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h)) _)
    obtain ⟨j,_,hj⟩ := mem_vars_rename e p hm
    exact ⟨j,hj⟩
  exact hs

/-- For a principal tuple, omitting a suitable row makes every remaining
subfamily of coordinates independent. -/
theorem omit_row [Nonempty τ] {y : J → K} (hy : Principal k y) (row : J → τ) :
    ∃ r : τ, ∀ (e : σ → J), Function.Injective e → (∀ i, row (e i) ≠ r) →
      AlgebraicIndependent k (y ∘ e) := by
  obtain ⟨f,hf⟩ := hy
  by_cases h : f.vars.Nonempty
  · obtain ⟨i,hi⟩ := h
    refine ⟨row i,fun e he hr => algebraicIndependent_iff.mpr ?_⟩
    intro p hp
    rw [← aeval_rename,hf] at hp
    by_contra hn
    obtain ⟨j,hj⟩ := vars_subset_range_of_dvd_rename e he hn hp hi
    exact hr j (congrArg row hj)
  have c := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  have zero := (hf f).mpr dvd_rfl
  rw [c,aeval_C] at zero
  have hf0 : f = 0 := c.trans (by
    rw [(algebraMap k K).injective (zero.trans (map_zero _).symm),map_zero])
  have ind : AlgebraicIndependent k y := algebraicIndependent_iff.mpr fun p hp =>
    zero_dvd_iff.mp (hf0 ▸ (hf p).mp hp)
  exact ⟨Classical.arbitrary τ,fun e he _ => ind.comp e he⟩

/-- Restricting a tuple to a subfamily preserves the principal relation
condition. Every factor of a nonzero relation in the smaller ring is
already supported on the smaller family of variables. -/
theorem principal_comp {y : τ → K} (hy : Principal k y) (e : σ → τ)
    (he : Function.Injective e) : Principal k (y ∘ e) := by
  classical
  by_cases hi : AlgebraicIndependent k (y ∘ e)
  · exact principal_independent hi
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨p,hp,hp0⟩ := hi
  obtain ⟨f,hf⟩ := hy
  rw [← aeval_rename,hf] at hp
  have hs := vars_subset_range_of_dvd_rename e he hp0 hp
  obtain ⟨r,rfl⟩ := exists_rename_eq_of_vars_subset_range f e he hs
  let φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k := aeval (Function.extend e X 0)
  have left (s : MvPolynomial σ k) : φ (rename e s) = s := by
    change aeval _ _ = _
    rw [aeval_rename,Function.extend_comp he,aeval_X_left_apply]
  refine ⟨r,fun s => ?_⟩
  rw [← aeval_rename,hf]
  exact ⟨fun h => by simpa only [left] using map_dvd φ h, map_dvd (rename e)⟩

/-- If an independent tuple of length n can be recovered rationally from
n+1 parameters, these parameters have a principal ideal of relations. -/
theorem principal_of_parameters [Finite σ] [Finite τ] (x : σ → K) (y : τ → K)
    (ind : AlgebraicIndependent k x)
    (dim : Nat.card τ = Nat.card σ + 1)
    (mem : ∀ i, x i ∈ adjoin k (Set.range y)) : Principal k y := by
  classical
  let E := adjoin k (Set.range y)
  let a : σ → E := fun i => ⟨x i,mem i⟩
  let b : τ → E := fun i => ⟨y i,subset_adjoin k _ ⟨i,rfl⟩⟩
  have gen : adjoin k (Set.range b) = ⊤ := by
    apply map_injective E.val
    rw [adjoin_map,IntermediateField.map_top,fieldRange_val,← Set.range_comp]
    rfl
  have alg : Algebra.IsAlgebraic (adjoin k (Set.range b)) E := by
    constructor
    intro r
    have hr : r ∈ adjoin k (Set.range b) := by rw [gen]; trivial
    exact isAlgebraic_algebraMap (A := E) (⟨r,hr⟩ : adjoin k (Set.range b))
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  let c : Option σ → E := fun j => j.elim 0 a
  let e : {j : Option σ // j ≠ none} → σ := fun j => j.val.get (Option.isSome_iff_ne_none.mpr j.2)
  have he : Function.Injective e := by
    rintro ⟨_ | i,hi⟩ ⟨_ | j,hj⟩ h
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    · exact Subtype.ext (congrArg some (show i = j from h))
  have hc : AlgebraicIndependent k (fun j : {j : Option σ // j ≠ none} => c j.val) := by
    have eq : (fun j : {j : Option σ // j ≠ none} => c j.val) = a ∘ e := by
      funext j
      rcases j with ⟨_ | i,hi⟩
      · exact (hi rfl).elim
      · rfl
    rw [eq]
    exact (AlgebraicIndependent.of_comp (x := a) E.val ind).comp e he
  have size : Fintype.card τ = Fintype.card (Option σ) := by
    rwa [Fintype.card_option,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  obtain ⟨f,hf⟩ := Fold.principal_of_height (Derivative.target_height c none hc b size alg)
  refine ⟨f,fun p => ?_⟩
  rw [← hf]
  change aeval (fun i => E.val (b i)) p = 0 ↔ _
  rw [← comp_aeval, AlgHom.comp_apply, ← map_zero E.val]
  exact E.val.injective.eq_iff

variable (e : J → Prop) [DecidablePred e] {x v : J → K}

/-- Every finite value of a pencil with independent coefficients has a
principal relation ideal, even if the scalar depends on the coefficients. -/
theorem principal_affine [Finite J] (ind : AlgebraicIndependent k (Sum.elim x v)) (t : K) :
    Principal k (affine e x v t) := by
  let a := affine e x v t
  let b : Option (J ⊕ J) → K := fun i => i.elim t (Sum.elim a v)
  let E := adjoin k (Set.range b)
  have ht : t ∈ E := subset_adjoin k _ ⟨none,rfl⟩
  have hv (j : J) : v j ∈ E := subset_adjoin k _ ⟨some (.inr j),rfl⟩
  have mem : ∀ i, Sum.elim x v i ∈ E := by
    rintro (j | j)
    · have ha : a j ∈ E := subset_adjoin k _ ⟨some (.inl j),rfl⟩
      have hm : (if e j then v j else 0) ∈ E := by split <;> [exact hv j; exact E.zero_mem]
      simpa [a,affine] using E.sub_mem ha (E.mul_mem ht hm)
    · exact hv j
  have hb := principal_of_parameters _ b ind (by simp) mem
  exact principal_comp hb (fun j => some (Sum.inl j)) (Option.some_injective _ |>.comp Sum.inl_injective)

/-- At infinity a pencil with independent coefficients is still independent. -/
theorem independent_infty (ind : AlgebraicIndependent k (Sum.elim x v)) :
    AlgebraicIndependent k (infty e x v) := by
  let f : J → J ⊕ J := fun j => if e j then .inr j else .inl j
  have hf : Function.LeftInverse (Sum.elim id id) f := by
    intro j
    simp [f,apply_ite]
  have eq : infty e x v = Sum.elim x v ∘ f := by
    funext j
    by_cases h : e j <;> simp [infty,f,h]
  rw [eq]
  exact ind.comp f hf.injective

end Schubert.PenAvoid
