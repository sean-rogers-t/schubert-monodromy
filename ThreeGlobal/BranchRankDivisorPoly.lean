module

public import ThreeGlobal.BranchRankDivisorField

/-!
# A defining equation in both diagonal factors

An irreducible relation on the diagonal block generates all the
relations on the ambient chart. When the two halves of the block
are separately free the equation uses variables from each half.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open MvPolynomial ThreePlane.Cover

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
    {x : I → L} {d : J → L}

theorem prime_equation (ht : (entryIdeal K d).height = 1) :
    ∃ p : MvPolynomial J K, Prime p ∧ entryIdeal K d = Ideal.span {p} := by
  have := entryIdeal_principal_of_height_le_one ht.le
  obtain ⟨p,hp⟩ := Submodule.IsPrincipal.principal (entryIdeal K d)
  change entryIdeal K d = Ideal.span {p} at hp
  have ne : p ≠ 0 := fun e => Ideal.ne_bot_of_height_eq_one ht
    (hp.trans (Ideal.span_singleton_eq_bot.mpr e))
  refine ⟨p,(Ideal.span_singleton_prime ne).mp ?_,hp⟩
  rw [← hp]
  exact RingHom.ker_isPrime _

theorem equation_pullback (ht : (entryIdeal K x).height ≤ 1)
    (u : J → I) (inj : Function.Injective u) (eq : x ∘ u = d)
    (dep : ¬AlgebraicIndependent K d)
    {p : MvPolynomial J K} (hp : entryIdeal K d = Ideal.span {p}) :
    entryIdeal K x = Ideal.span {rename u p} := by
  have := entryIdeal_principal_of_height_le_one ht
  obtain ⟨q,hq⟩ := Submodule.IsPrincipal.principal (entryIdeal K x)
  change entryIdeal K x = Ideal.span {q} at hq
  have support : (q.vars : Set I) ⊆ Set.range u := by
    intro i hi
    by_contra ne
    let v : J → {k : I // k ≠ i} := fun j => ⟨u j,fun h => ne ⟨j,h⟩⟩
    have hv : Function.Injective v := fun _ _ h => inj (congrArg Subtype.val h)
    apply dep
    rw [← eq]
    exact (independent_except_of_principal hq hi).comp v hv
  obtain ⟨w,rfl⟩ := exists_rename_eq_of_vars_subset_range q u inj support
  have iff (z : MvPolynomial J K) : rename u z ∈ entryIdeal K x ↔ z ∈ entryIdeal K d := by
    change aeval x (rename u z) = 0 ↔ aeval d z = 0
    rw [aeval_rename,eq]
  have div : p ∣ w := by
    rw [← Ideal.mem_span_singleton,← hp,← iff,hq,Ideal.mem_span_singleton]
  apply le_antisymm
  · rw [hq,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact map_dvd _ div
  rw [Ideal.span_singleton_le_iff_mem,iff,hp,Ideal.mem_span_singleton]

theorem variable_outside (u : J → I) (inj : Function.Injective u)
    (hi : AlgebraicIndependent K (x ∘ u)) {p : MvPolynomial I K}
    (ne : p ≠ 0) (e : p ∈ entryIdeal K x) : ∃ i ∈ p.vars, i ∉ Set.range u := by
  by_contra! h
  obtain ⟨w,rfl⟩ := exists_rename_eq_of_vars_subset_range p u inj (fun _ hi => h _ hi)
  change aeval x (rename u w) = 0 at e
  rw [aeval_rename] at e
  exact ne ((congrArg (rename u) (algebraicIndependent_iff.mp hi w e)).trans (map_zero _))

theorem mixed_variables {a : J → L} {b : T → L} (ha : AlgebraicIndependent K a)
    (hb : AlgebraicIndependent K b) {p : MvPolynomial (J ⊕ T) K}
    (ne : p ≠ 0) (e : p ∈ entryIdeal K (Sum.elim a b)) :
    (∃ i, Sum.inl i ∈ p.vars) ∧ ∃ j, Sum.inr j ∈ p.vars := by
  constructor
  · obtain ⟨i|j,h,n⟩ := variable_outside (x := Sum.elim a b) Sum.inr Sum.inr_injective hb ne e
    · exact ⟨i,h⟩
    exact (n ⟨j,rfl⟩).elim
  obtain ⟨i|j,h,n⟩ := variable_outside (x := Sum.elim a b) Sum.inl Sum.inl_injective ha ne e
  · exact (n ⟨i,rfl⟩).elim
  exact ⟨j,h⟩

end ThreePlane.Exchange.Branch
