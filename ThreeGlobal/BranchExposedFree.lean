module

public import ThreeGlobal.BranchExposedIndex

/-!
# Free lift parameters over a pair of incidence charts
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch Block Obstruction ThreePlane.Cover Residual

variable (g : PacketChart K t) {ar : ι → Arrows n L} {X : g.Graphs L}
    {T : Fiber ar t} {P : Fiber ar r}


variable {i j : VectorZ ι n} (a : Chart K g.inside i) (b : Chart K g.outside j)
    (x : a.Slot → L) (y : b.Slot → L)
    (F : VertexMaps (b.size true) (a.size false) L)


def cutTuple (X : g.Graphs L) (ar : ι → Arrows n L) :
    (a.Slot ⊕ b.Slot) ⊕ (a.LiftSlot b ⊕ g.Planes) → L :=
  Sum.elim (Sum.elim x y) (Sum.elim
    (a.pairParameters b x y (g.extensionBlock X ar) F ∘ Sum.inr) (g.planeEntries X))

theorem cutTuple_eq (X : g.Graphs L) (ar : ι → Arrows n L) :
    g.cutTuple a b x y F X ar =
      Sum.elim (a.pairParameters b x y (g.extensionBlock X ar) F) (g.planeEntries X) ∘
        (Equiv.sumAssoc _ _ _).symm := by
  funext k
  rcases k with ((i|i)|i|i) <;> rfl

theorem cutTuple_recover
    (hm : a.outer x = g.restriction X ar) (hn : b.outer y = g.quotient X ar)
    (lift : a.LiftEquation b x y (g.extensionBlock X ar) F) :
    a.pairRecover b (a.pairParameters b x y (g.extensionBlock X ar) F) = g.sides X ar := by
  rw [a.pairRecover_parameters b _ _ _ _ lift,hm,hn]
  rfl

theorem cutTuple_free [Fintype ι] (q : Problem K ar t) (hx : g.packet X = T.val)
    (hm : a.outer x = g.restriction X ar) (hn : b.outer y = g.quotient X ar)
    (lift : a.LiftEquation b x y (g.extensionBlock X ar) F)
    (card : Nat.card (a.PairSlot b) = Nat.card g.Sides) :
    AlgebraicIndependent K (g.cutTuple a b x y F X ar) := by
  rw [g.cutTuple_eq]
  refine AlgebraicIndependent.comp ?_ _ (Equiv.sumAssoc _ _ _).symm.injective
  apply (square_parameters (x := Sum.elim (a.pairParameters b x y (g.extensionBlock X ar) F)
    (g.planeEntries X)) (g.marks_free q hx) (by rw [Nat.card_sum,card,Nat.card_sum (α := g.Sides)]) ?_).1
  let w := Sum.elim (a.pairParameters b x y (g.extensionBlock X ar) F) (g.planeEntries X)
  let D := coordField K w
  rintro (k|k)
  · have eq : D.val ∘ a.pairRecover b (fieldEntries K w ∘ Sum.inl) = g.sides X ar := by
      rw [a.pairRecover_map]
      exact g.cutTuple_recover a b x y F hm hn lift
    change g.sides X ar k ∈ D
    rw [← eq]
    exact (a.pairRecover b (fieldEntries K w ∘ Sum.inl) k).property
  exact IntermediateField.subset_adjoin K _ ⟨.inr k,rfl⟩

end PacketChart

end ThreePlane.Exchange
