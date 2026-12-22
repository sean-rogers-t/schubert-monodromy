module

public import Schubert.StalkSquare
public import Schubert.StalkOrder

@[expose] public section

/-! # The actual stalk map at a marked solution in graph coordinates -/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory FrameMap GrassIncidence Descent Global Witness Jet

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ} [DecidableEq (TgtIdx α β a)] {γ : ι → Type u} [∀ i, Fintype (γ i)]
  (z : SFrame K α β a) (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (norm : Normalized s (FrameMap.forget z))
  (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)
  (op : OpenTail z.1.1 (FrameMap.forget z))
  (D : Model α β (fun i => Fintype.card (γ i))) (x : Spec ↧K ⟶ D.X)
  (hx : (D.source _ x).2.1 = H z.1.1)
  (hy : ∀ i, ((D.source _ x).1 i).toSubmodule = LinearMap.range (frameLin (FrameMap.forget z) i))

attribute [local instance] algebra



variable (p : Spec ↧K ⟶ CategoryTheory.Limits.pullback D.proj
    (CategoryTheory.Limits.prod.snd : Limits.prod (Spec ↧K) D.Y ⟶ D.Y))
    (hp : p ≫ CategoryTheory.Limits.pullback.fst _ _ = x)
    (hb : p ≫ proj D.proj K ≫ CategoryTheory.Limits.prod.fst = 𝟙 _)

include norm dim lines op hx hy hp hb in
theorem solution_stalks :
    ∃ (e : sourceLocal s z ≃+* ring p) (b : targetLocal s z ≃+* ring (p ≫ proj D.proj K)),
      ((proj D.proj K).stalkMap (atPoint p)).hom.comp b.toRingHom =
        e.toRingHom.comp (pullback s z) := by
  subst x
  exact stalk_comparison D.proj p hb
    (source z s D _ norm dim lines op hx hy) (target z s D _ norm hy)
    (pullback s z) (pull_scalar z s) (univ_projection z s norm dim lines op D _ hx hy)

include norm dim lines op hx hy hp hb in
theorem square_of_chart (order : Ramification s z) :
    SquareAt (proj D.proj K) (atPoint p) := by
  obtain ⟨e,b,eq⟩ := solution_stalks z s norm dim lines op D x hx hy p hp hb
  have ho : ExactSquare (A:=sourceLocal s z) (B:=targetLocal s z) (pullback s z) := by
    unfold ExactSquare
    exact order
  exact transfer (A:=sourceLocal s z) (B:=targetLocal s z)
    (C:=ring p) (D:=ring (p ≫ proj D.proj K)) (φ:=pullback s z)
    (ψ:=((proj D.proj K).stalkMap (atPoint p)).hom) e b eq ho

end Schubert.Stalk
