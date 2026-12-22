module

public import Schubert.SpreadDoubleStrict

@[expose] public section

/-! # The actual double-point scheme at geometric branch specializations -/

noncomputable section
namespace Schubert.Divisorial
open AlgebraicGeometry CategoryTheory IsLocalRing Relative Global Stalk FiberStalk Double DualNumber

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β) (pos : ∀ i, 0 < a i)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem spread_double (η : Relative.Marked k α β a)
    (cod : Order.coheight η = 1) (sq : SquareAt (projection k α β a) η)
    (sur : Function.Surjective ((projection k α β a).residueFieldMap η).hom) :
    ∃ W : (Relative.Marked k α β a).Opens, η ∈ W ∧
      ∀ {K : Type u} [Field K] [Algebra k K] (T : Data K α β a),
        point k T ∈ ramificationSet k α β a → point k T ∈ W → η ⤳ point k T →
        DoublePoint (fiberIdealAt (projection K α β a) (point K T)) := by
  let := (marked_domain_factors k hk).domain η
  let := marked_dvr k hk η cod
  let := projection_proper k α β a
  obtain ⟨W,hW,spread⟩ := SpreadDouble.spread (projection k α β a) CategoryTheory.Limits.prod.fst
    η sq sur
  refine ⟨W,hW,?_⟩
  intro L _ _ T ram mem sp
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  obtain ⟨r,s,p,-,c,e⟩ := relative_squares k L α β a
  have h : marked L (a:=a) T ≫ toField L α β a = 𝟙 _ := (marked_field L T).trans (Spec.map_id _)
  have eq : marked L (a:=a) T ≫ r = marked k (a:=a) T := by
    apply marked_ext
    · rw [Category.assoc,e,marked_absolute,marked_absolute]
    · rw [Category.assoc,p.toCommSq.w,← Category.assoc,h,Category.id_comp,marked_field]
  have hh := spread (projection L α β a) CategoryTheory.Limits.prod.fst r s p c
    (marked L (a:=a) T) ((Category.assoc _ _ _).trans h)
  rw [eq] at hh
  obtain ⟨t,ht,ht₂,gen⟩ := hh mem sp
  refine ⟨quotient_sub _ _,t,ht,?_,ht₂,gen⟩
  obtain ⟨good,sing⟩ := (ramification_point k hk cap total T).mp ram
  intro tm
  exact SpreadDouble.strict hk cap total T (good.line_dim k (Nat.add_pos_left hk _)) sing
    (gen.trans (sup_le le_rfl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr tm))))

omit [CharZero k] in
/-- The stalk on the actual scheme fiber over the original k-scheme at
the point picked out by T is the dual-number algebra over K. -/
theorem actual_dual (T : Data K α β a)
    (dbl : DoublePoint (fiberIdealAt (projection K α β a) (point K T))) :
    let f := projection k α β a
    let x := marked k (a:=a) T
    let p := liftPoint f x
    letI := scalars p (CategoryTheory.Limits.pullback.snd f (x ≫ f))
    Nonempty (K[ε] ≃ₐ[K] ring p) := by
  let x := marked k (a:=a) T
  let y := marked K (a:=a) T
  let f := projection k α β a
  let g := projection K α β a
  let π := CategoryTheory.Limits.pullback.snd f (x ≫ f)
  let p := liftPoint f x
  let := scalars p π
  let := scalars y (g ≫ CategoryTheory.Limits.prod.fst)
  obtain ⟨m,sq,hy'⟩ := paste_points (toAbsolute k α β a) (toAbsolute K α β a)
    (problem α β a).proj f g (down k α β a) (down K α β a)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) x y
    ((marked_absolute k (a:=a) T).trans (marked_absolute K (a:=a) T).symm)
  have yb : y ≫ g ≫ CategoryTheory.Limits.prod.fst = 𝟙 _ :=
    (marked_field K (a:=a) T).trans (Spec.map_id _)
  obtain ⟨a₁⟩ := fiber_iso g y (g ≫ CategoryTheory.Limits.prod.fst) yb dbl
  obtain ⟨a₂⟩ := quotient_alg_iso y g sq p hy' (CategoryTheory.Limits.pullback.lift_snd _ _ _)
    CategoryTheory.Limits.prod.fst ((Category.assoc _ _ _).trans yb)
  exact ⟨a₁.trans a₂⟩

end Schubert.Divisorial
