module

public import Schubert.ParameterSpread

@[expose] public section

/-! # Spreading exact square parameters on the marked projection -/

noncomputable section
namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Stalk

universe u
variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]
    (α β : Type u) [Fintype α] [Fintype β] {ι : Type u} [Fintype ι] (a : ι → ℕ)

theorem relative_squares :
    ∃ (r : Marked K α β a ⟶ Marked k α β a) (s : Base K α β a ⟶ Base k α β a),
      IsPullback r (toField K α β a) (toField k α β a)
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      IsPullback s prod.fst prod.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      r ≫ projection k α β a = projection K α β a ≫ s ∧
      r ≫ toAbsolute k α β a = toAbsolute K α β a := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let T := (problem α β a).Y
  have t := (IsPullback.of_hasBinaryProduct' (Spec ↧k) T).flip
  have b : IsPullback (down K α β a) prod.fst (terminal.from T)
      (j ≫ terminal.from (Spec ↧k)) := by
    rw [terminalIsTerminal.hom_ext (j ≫ _) (terminal.from _)]
    exact (IsPullback.of_hasBinaryProduct' (Spec ↧K) T).flip
  let s : Base K α β a ⟶ Base k α β a :=
    t.lift (down K α β a) (prod.fst ≫ j) (b.toCommSq.w.trans (Category.assoc _ _ _).symm)
  have p : IsPullback s prod.fst prod.fst j := IsPullback.of_right' b t
  have m : IsPullback (toAbsolute K α β a) (projection K α β a) (problem α β a).proj
      (s ≫ down k α β a) := by
    rw [show s ≫ down k α β a = _ from t.lift_fst _ _ _]
    exact IsPullback.of_hasPullback _ _
  have q := IsPullback.of_hasPullback (problem α β a).proj (down k α β a)
  have r := IsPullback.of_right' m q
  exact ⟨_,s,r.paste_vert p,p,r.toCommSq.w,q.lift_fst _ _ _⟩

variable {α β a}

/-- A single source neighborhood works after all field extensions and
for all its geometric points specializing the given point. -/
theorem spread_square [CharZero k] (hk : 0 < Fintype.card α)
    (η : Marked k α β a) (sq : SquareAt (projection k α β a) η) :
    ∃ W : (Marked k α β a).Opens, η ∈ W ∧
      ∀ {K : Type u} [Field K] [Algebra k K] (T : Total K α β (Model.inputRanks α β a)),
        atPoint (marked k (a:=a) T) ∈ W → η ⤳ atPoint (marked k (a:=a) T) →
        SquareAt (projection K α β a) (atPoint (marked K (a:=a) T)) := by
  have := base_smooth k α β a
  have : Smooth (projection k α β a ≫ prod.fst) := marked_smooth k hk
  obtain ⟨W,hW,spread⟩ := Parameter.spread (projection k α β a) prod.fst η sq
  refine ⟨W,hW,?_⟩
  intro L _ _ T mem sp
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨r,s,p,q,c,e⟩ := relative_squares k L α β a
  have h : marked L (a:=a) T ≫ toField L α β a = 𝟙 _ := (marked_field L T).trans (Spec.map_id _)
  have eq : marked L (a:=a) T ≫ r = marked k (a:=a) T := by
    apply marked_ext
    · rw [Category.assoc,e,marked_absolute,marked_absolute]
    · rw [Category.assoc,p.toCommSq.w,← Category.assoc,h,Category.id_comp,marked_field]
  refine spread _ prod.fst r s p q c (marked L (a:=a) T) h ?_ ?_
  · rwa [eq]
  · rwa [eq]

end Schubert.Relative
