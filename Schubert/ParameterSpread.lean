module

public import Schubert.ParameterCompatibility

@[expose] public section

/-! # Spreading the index-two equation to geometric specializations

The source and target need only be smooth over a field of characteristic
zero. At a point with an exact square in local parameters, there is a
single open neighborhood such that every geometric specialization still
in that open has an exact square in its actual local rings.
-/

noncomputable section
namespace Schubert.Parameter
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk

universe u
variable {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (f : X ⟶ Y)

theorem sections (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ f ⁻¹ᵁ V)
    {η : X} (h : η ∈ U) (sq : SquareAt f η) :
    ∃ (a : Γ(X,U)) (b : Γ(Y,V)) (c d : Γ(X,U)), germ h a ∈ maximalIdeal (X.presheaf.stalk η) ∧
      germ h a ∉ maximalIdeal (X.presheaf.stalk η) ^ 2 ∧
      germ (show f η ∈ V from le h) b ∈ maximalIdeal (Y.presheaf.stalk (f η)) ∧
      germ (show f η ∈ V from le h) b ∉ maximalIdeal (Y.presheaf.stalk (f η)) ^ 2 ∧
      IsUnit (germ h c) ∧ IsUnit (germ h d) ∧ c*(f.appLE V U le).hom b = a^2*d := by
  let L := (X.presheaf.stalk η).carrier
  let P := (Y.presheaf.stalk (f η)).carrier
  have h' : f η ∈ V := le h
  let : Algebra Γ(X,U) L := (germ h).toAlgebra
  let : Algebra Γ(Y,V) P := (germ h').toAlgebra
  let M := (hU.primeIdealOf ⟨η,h⟩).asIdeal.primeCompl
  let N := (hV.primeIdealOf ⟨f η,h'⟩).asIdeal.primeCompl
  have : IsLocalization M L := hU.isLocalization_stalk ⟨η,h⟩
  have : IsLocalization N P := hV.isLocalization_stalk ⟨f η,h'⟩
  exact clear_square (L:=L) (P:=P) M N (f.appLE V U le).hom (f.stalkMap η).hom
    (germ_app f le h) sq

theorem spread (base : Y ⟶ Spec ↧k) [Smooth base] [Smooth (f ≫ base)]
    (η : X) (sq : SquareAt f η) :
    ∃ W : X.Opens, η ∈ W ∧
      ∀ {K : Type u} [Field K] [Algebra k K] [CharZero K] {X' Y' : Scheme.{u}}
        (f' : X' ⟶ Y') (base' : Y' ⟶ Spec ↧K) (r : X' ⟶ X) (s : Y' ⟶ Y),
      IsPullback r (f' ≫ base') (f ≫ base) (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
      IsPullback s base' base (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
      r ≫ f = f' ≫ s → ∀ x : Spec ↧K ⟶ X', x ≫ f' ≫ base' = 𝟙 _ →
      atPoint (x ≫ r) ∈ W → η ⤳ atPoint (x ≫ r) → SquareAt f' (atPoint x) := by
  obtain ⟨V,hV,v,-⟩ := exists_isAffineOpen_mem_and_subset (show f η ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U,hU,u,le⟩ := exists_isAffineOpen_mem_and_subset (show η ∈ f ⁻¹ᵁ V from v)
  obtain ⟨a,b,c,d,ha,ha₂,hb,hb₂,hc,hd,eq⟩ := sections f hU hV le u sq
  obtain ⟨δ,hδ⟩ := detects (f ≫ base) hU u a ha ha₂
  obtain ⟨θ,hθ⟩ := detects base hV v b hb hb₂
  refine ⟨((X.basicOpen c ⊓ X.basicOpen d) ⊓ X.basicOpen (δ a)) ⊓ f ⁻¹ᵁ Y.basicOpen (θ b),
    ⟨⟨⟨(X.mem_basicOpen _ _ u).mpr hc,(X.mem_basicOpen _ _ u).mpr hd⟩,
      (X.mem_basicOpen _ _ u).mpr hδ⟩,(Y.mem_basicOpen _ _ v).mpr hθ⟩,?_⟩
  intro K _ _ _ X' Y' f' base' r s pbX pbY comm x hx mem sp
  have h : r (atPoint x) ∈ U := X.basicOpen_le c mem.1.1.1
  have yy : s (atPoint (x ≫ f')) = f (r (atPoint x)) :=
    congrArg (fun g => g (atPoint x)) comm.symm
  have h' : s (atPoint (x ≫ f')) ∈ V := yy.symm ▸ (show f (r (atPoint x)) ∈ V from le h)
  have sp' : f η ⤳ s (atPoint (x ≫ f')) := by
    rw [yy]
    exact sp.map f.continuous
  have tm : s (atPoint (x ≫ f')) ∈ Y.basicOpen (θ b) := by
    rw [yy]
    exact mem.2
  refine geo_square comm hU hV le x h h' ?_ ?_
    ((X.mem_basicOpen _ _ h).mp mem.1.1.1) ((X.mem_basicOpen _ _ h).mp mem.1.1.2) eq
  · exact geo_strong pbX x hx hU h a (specializes_nonunit sp u h ha) δ
      ((X.mem_basicOpen _ _ h).mp mem.1.2)
  · exact geo_strong pbY (x ≫ f') ((Category.assoc _ _ _).trans hx) hV h' b
      (specializes_nonunit sp' v h' hb) θ ((Y.mem_basicOpen _ _ h').mp tm)

end Schubert.Parameter
