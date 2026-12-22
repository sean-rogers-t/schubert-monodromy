module

public import Schubert.SingleLift

@[expose] public section

/-!
# An open of branch values with one geometric ramification point

The excluded set is formed in the fiber product, with the diagonal
removed there. In particular a multiplicity of geometric points over
a single ordinary scheme point is detected.
-/

noncomputable section
namespace Schubert.FiberDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing ProperOpen

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]

theorem single_near (b : Y) (hb : IsGenericPoint b (closure (branch f)))
    (h : Single f (ramification f) b) :
    ∃ V : Y.Opens, b ∈ V ∧ ∀ y ∈ branch f, y ∈ V → Single f (ramification f) y := by
  let p := pullback.fst f f
  let q := pullback.snd f f
  let g := p ≫ f
  have eq : g = q ≫ f := pullback.condition
  let Z : Scheme.{u} := pullback f f
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  let C := (p ⁻¹' (etalePart f : Set X)ᶜ) ∩ (q ⁻¹' (etalePart f : Set X)ᶜ)
  let U := (g ⁻¹' (finiteOpen f : Set Y)) ∩ (Set.range (pullback.diagonal f))ᶜ
  have hc : IsClosed C := ((etalePart f).isOpen.isClosed_compl.preimage p.continuous).inter
    ((etalePart f).isOpen.isClosed_compl.preimage q.continuous)
  have hu : IsOpen U := ((finiteOpen f).isOpen.preimage g.continuous).inter
    (pullback.diagonal f).isClosedEmbedding.isClosed_range.isOpen_compl
  have both (t : Z) (ht : t ∈ C ∩ U) : p t ∈ ramification f ∧ q t ∈ ramification f := by
    have e : g t = f (q t) := congrArg (fun a : Z ⟶ Y => a t) eq
    exact ⟨⟨ht.2.1,ht.1.1⟩,⟨e ▸ (show g t ∈ finiteOpen f from ht.2.1),ht.1.2⟩⟩
  have branch_of (t : Z) (ht : t ∈ C ∩ U) : b ⤳ g t := by
    apply hb.specializes
    apply subset_closure
    rw [branch_eq]
    exact ⟨p t,(both t ht).1,rfl⟩
  have avoid (t : Z) (ht : t ∈ C ∩ U) : g t ≠ b :=
    fun e => ht.2.2 ((single_iff _).mp h t (both t ht).1 (both t ht).2 e)
  obtain ⟨V,hV,ho⟩ := Spread.remove g hc hu b branch_of avoid
  refine ⟨V,hV,fun y _ hy => (single_iff _).mpr ?_⟩
  intro t hp hq he
  by_contra hn
  have e : g t = y := he
  exact ho t ⟨⟨hp.2,hq.2⟩,hp.1,hn⟩ (e.symm ▸ hy)

end Schubert.FiberDescent
