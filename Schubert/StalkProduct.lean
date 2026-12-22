module

public import Schubert.StalkTransport
public import Schubert.RelativeMarked

@[expose] public section

/-! # Stalk comparison for a projection after extending scalars to the residue field -/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Jet

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Y)

abbrev proj (K : Type u) [Field K] :=
  pullback.snd f (prod.snd : Spec ↧K ⨯ Y ⟶ Y)

theorem stalk_comparison
    (x : Spec ↧K ⟶ pullback f (prod.snd : Spec ↧K ⨯ Y ⟶ Y))
    (base : x ≫ proj f K ≫ prod.fst = 𝟙 _)
    {σ τ : Type u} {v : σ → K} {w : τ → K} {I : Ideal (MvPolynomial σ K)}
    {J : Ideal (MvPolynomial τ K)} {h : I ≤ RingHom.ker (evalK v).toRingHom}
    {j : J ≤ RingHom.ker (evalK w).toRingHom}
    (c : Chart h (x ≫ pullback.fst _ _)) (d : Chart j ((x ≫ pullback.fst _ _) ≫ f))
    (g : Local j →+* Local h) (constants : g.comp (scalar j) = scalar h)
    (sq : Spec.map (CommRingCat.ofHom g) ≫ d.univ = c.univ ≫ f) :
    ∃ (e : Local h ≃+* ring x) (b : Local j ≃+* ring (x ≫ proj f K)),
      ((proj f K).stalkMap (atPoint x)).hom.comp b.toRingHom = e.toRingHom.comp g := by
  let p := (prod.snd : Spec ↧K ⨯ Y ⟶ Y)
  let a := pullback.fst f p
  let l := prod.lift (Spec.map (CommRingCat.ofHom (scalar h))) (c.univ ≫ f)
  let u := pullback.lift c.univ l (prod.lift_snd _ _).symm
  let t := prod.lift (Spec.map (CommRingCat.ofHom (scalar j))) d.univ
  have uf : u ≫ proj f K = l := pullback.lift_snd _ _ _
  have ext {Z : Scheme.{u}} (r s : Z ⟶ pullback f p) (hr : r ≫ a = s ≫ a)
      (hb : r ≫ proj f K ≫ prod.fst = s ≫ proj f K ≫ prod.fst) : r = s := by
    apply pullback.hom_ext hr
    apply prod.hom_ext
    · exact (Category.assoc _ _ _).trans (hb.trans (Category.assoc _ _ _).symm)
    · change (r ≫ proj f K) ≫ p = (s ≫ proj f K) ≫ p
      rw [Category.assoc,Category.assoc,proj,← pullback.condition,
        ← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ f) hr
  have ub : u ≫ proj f K ≫ prod.fst = Spec.map (CommRingCat.ofHom (scalar h)) := by
    rw [← Category.assoc,uf]
    exact prod.lift_fst _ _
  obtain ⟨e,he⟩ := c.iso x (proj f K ≫ prod.fst) a base rfl ext u
    (pullback.lift_fst _ _ _) ub
  have xp : (x ≫ proj f K) ≫ p = (x ≫ a) ≫ f := by
    rw [Category.assoc,Category.assoc]
    exact congrArg (x ≫ ·) (pullback.condition (f:=f) (g:=p)).symm
  obtain ⟨b,hb⟩ := d.iso (x ≫ proj f K) prod.fst p ((Category.assoc _ _ _).trans base) xp
    (fun _ _ hs hf => prod.hom_ext hf hs) t (prod.lift_snd _ _) (prod.lift_fst _ _)
  refine ⟨e,b,compare x _ u t g e b he hb ?_⟩
  rw [uf]
  apply prod.hom_ext
  · rw [Category.assoc,show t ≫ prod.fst = _ from prod.lift_fst _ _,
      show l ≫ prod.fst = _ from prod.lift_fst _ _,← Spec.map_comp,Spec.map_inj]
    exact CommRingCat.hom_ext constants
  · rw [Category.assoc,show t ≫ prod.snd = _ from prod.lift_snd _ _,
      show l ≫ prod.snd = _ from prod.lift_snd _ _]
    exact sq

end Schubert.Stalk
