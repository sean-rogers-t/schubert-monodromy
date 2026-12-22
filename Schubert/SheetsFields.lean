module

public import Schubert.GenericInput
public import Schubert.GenericPivotLifts

@[expose] public section

/-!
# Generic fields of the moving-frame projection

Keep the specified base field rather than assuming algebraic closure of
the constants. Over that field the two function fields are rational, each
with its own independent tuple. The inclusion is specified by the actual
coordinate formulas of the forgetful map.
-/

noncomputable section
namespace Schubert.Sheets
open FrameMap Intrinsic FrameInputs Relative MvPolynomial

variable {k F S E : Type*} [Field k] [Field F] [Field S] [Field E]
  [Algebra k F] [Algebra k S] [Algebra k E]


theorem ext_on_generators {τ : Type*} (x : τ → F)
    (gen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (f g : F →ₐ[k] E) (h : ∀ i, f (x i) = g (x i)) : f = g := by
  apply AlgHom.ext
  intro t
  have ht : t ∈ IntermediateField.adjoin k (Set.range x) := by rw [gen]; trivial
  refine IntermediateField.adjoin_induction k (motive := fun z _ => f z = g z)
    ?_ ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro a
    rw [f.commutes,g.commutes]
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,map_mul,ha,hb]

theorem map_generators {τ : Type*} (x : τ → F) (hx : AlgebraicIndependent k x)
    (gen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (y : τ → E) (hy : AlgebraicIndependent k y) :
    ∃! f : F →ₐ[k] E, ∀ i, f (x i) = y i := by
  let J := IntermediateField.adjoin k (Set.range x)
  let eq : J ≃ₐ[k] F := (IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv
  let g : J →ₐ[k] E := (IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp hy)).comp hx.aevalEquivField.symm.toAlgHom
  let f := g.comp eq.symm.toAlgHom
  have ok (i) : f (x i) = y i := by
    let u := hx.aevalEquivField (algebraMap (MvPolynomial τ k) _ (X i))
    have e : eq u = x i := by
      change u.val = x i
      simp [u]
    rw [← e]
    simp [f,g,u]
  exact ⟨f,ok,fun f' hf' => ext_on_generators x gen f' f fun i => (hf' i).trans (ok i).symm⟩

universe u

/-- Rational coordinates generate the entire fraction field. -/
theorem tuple_generates (k τ : Type u) [Field k] :
    IntermediateField.adjoin k (Set.range (tuple k τ)) = ⊤ := by
  let A := MvPolynomial τ k
  let L := IntermediateField.adjoin k (Set.range (tuple k τ))
  have mem (P : A) : algebraMap A (Rational k τ) P ∈ L := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [show C a = algebraMap k A a from rfl,← IsScalarTower.algebraMap_apply]
      exact L.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact L.mul_mem hp (IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  apply top_unique
  intro s _
  obtain ⟨P,Q,_,rfl⟩ := IsFractionRing.div_surjective A s
  exact L.div_mem (mem P) (mem Q)

/-- A description of the two generic points and the inclusion of fields.
No finiteness, separability, or monodromy hypothesis occurs here. -/
structure Cover (k : Type*) [Field k] [Algebra k F] [Algebra k S]
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    [Algebra F S] (y : Target F α β (fun i => Fintype.card β - a i))
    (z : SFrame S α β a) : Prop where
  hk : 0 < Fintype.card α
  hm : 0 < Fintype.card β
  cap : ∀ i, a i ≤ Fintype.card β
  total : ∑ i, a i = Fintype.card α * Fintype.card β
  independent : AlgebraicIndependent k (tEquiv (a:=a) y)
  full : IntermediateField.adjoin k (Set.range (tEquiv (a:=a) y)) = ⊤
  basis : AlgebraicIndependent k (entries z)
  generate : IntermediateField.adjoin k (Set.range (entries z)) = ⊤
  projection : forget z = mapTarget S y

section Universal
variable (k : Type u) [Field k] [CharZero k] {α β ι : Type u}
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

abbrev Input (k α β : Type u) [Field k] [Fintype β] {ι : Type u} (a : ι → ℕ) :=
  Rational k (TgtIdx α β a)
abbrev Marked (k α β : Type u) [Field k] [Fintype β] {ι : Type u} (a : ι → ℕ) :=
  Rational k (SrcIdx α β a)

/-- The universal forgetful map embeds the independent input field in
the independent marked field. The first field may be given in any
independent generating coordinate system. -/
theorem universal (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target F α β (fun i => Fintype.card β - a i)) [Algebra k F]
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (gen : IntermediateField.adjoin k (Set.range (tEquiv (a:=a) y)) = ⊤) :
    ∃ _ : Algebra F (Marked k α β a), IsScalarTower k F (Marked k α β a) ∧
      Cover k y (generic_source k α β a) := by
  classical
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  obtain ⟨w,_,_,_,hw⟩ := Witness.exists_transverse k α β a hk hm cap total
  let z := generic_source k α β a
  have hv := generic_values e w hw.1 z generic_source_independent
  obtain ⟨φ,hφ,_⟩ := map_generators _ hy gen _ hv
  let := φ.toRingHom.toAlgebra
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm,
    hk,hm,cap,total,hy,gen,generic_source_independent,?_,?_⟩
  · rw [generic_source,entries_unflatten]
    exact tuple_generates _ _
  · apply (tEquiv (a:=a)).injective
    change values z = tEquiv (a:=a) (targetMap φ.toRingHom y)
    rw [Descent.tEquiv_targetMap]
    exact (funext hφ).symm

theorem standard (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ _ : Algebra (Input k α β a) (Marked k α β a),
      IsScalarTower k (Input k α β a) (Marked k α β a) ∧
      Cover k (genericFrame k α β a) (generic_source k α β a) := by
  apply universal k hk hm cap total _ (genericFrame_indep k)
  rw [genericFrame,LinearEquiv.apply_symm_apply]
  exact tuple_generates _ _

end Universal
end Schubert.Sheets
