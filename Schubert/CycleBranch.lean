module

public import Schubert.GeometricDouble
public import Schubert.CycleDouble

@[expose] public section

/-! # Multiplicity two on the geometric fiber, measured by its local length -/

noncomputable section
namespace Schubert.Divisorial
open AlgebraicGeometry CategoryTheory Global Intrinsic IsLocalRing

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- A common open, dense in the branch locus, on which the unique
critical solution contributes two by the local-length definition.
The stalk is taken on the pullback along the actual field-valued input.
No comparison between a parameter order and a local length is assumed. -/
theorem branch_length (k : Type u) [Field k] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (hd : 1 < sheetCount k α β a hk) :
    ∃ V : (Relative.Base k α β a).Opens, V ≤ Relative.finiteOpen k α β a ∧
      (branchSet k α β a ∩ (V : Set _)).Nonempty ∧
      closure (branchSet k α β a ∩ (V : Set _)) = closure (branchSet k α β a) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (B : Inputs E α β (Model.inputRanks α β a)),
        Relative.input k (a:=a) B (closedPoint E) ∈ branchSet k α β a →
        Relative.input k (a:=a) B (closedPoint E) ∈ V →
        ∃ T : Data E α β a, T.1 = B ∧
          (∀ H : SolutionsGr E α β, Critical (d:=fun i => Fintype.card β - a i) H B ↔ H = T.2.1) ∧
          (let f := Relative.projection k α β a
           let x := Relative.marked k (a:=a) T
           let p := FiberStalk.liftPoint f x
           Module.length (Stalk.ring p) (Stalk.ring p) = 2) := by
  obtain ⟨_,_,x,hx,_,_,_,_,_,_,_,_,_,V,hV,le,cl,h⟩ := geometric_double k hk hm pos cap total hd
  have hb : Relative.projection k α β a x ∈ branchSet k α β a := by
    rw [← image_eq_branch]; exact ⟨x,hx,rfl⟩
  refine ⟨V,le,⟨_,hb,hV⟩,cl,?_⟩
  intro E _ _ B hb hv
  obtain ⟨T,hT,_,crit,_,_,_,dual,_⟩ := h E B hb hv
  let f := Relative.projection k α β a
  let y := Relative.marked k (a:=a) T
  let p := FiberStalk.liftPoint f y
  let := Double.scalars p (CategoryTheory.Limits.pullback.snd f (y ≫ f))
  obtain ⟨e⟩ := dual
  exact ⟨T,hT,crit,Cycles.length_double e⟩

end Schubert.Divisorial
