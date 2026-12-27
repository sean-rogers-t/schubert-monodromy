module

public import ThreeGlobal.BranchLabelLift
public import ThreeGlobal.BranchCliqueGeneric
public import ThreeGlobal.BranchSplit
public import ThreeGlobal.BranchLabelRationalFixed

/-!
# Independence before and after marking the two cuts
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


abbrev Planes := Σ v : ArmVertex ι n, g.Cod v × g.Dom v
abbrev Sides := Index g.inside ⊕ Index g.outside ⊕ ExtensionIndex g.inside g.outside

def planeEntries (X : g.Graphs L) : g.Planes → L :=
  fun k => X k.1 k.2.1 k.2.2

def sides (X : g.Graphs L) (ar : ι → Arrows n L) : g.Sides → L :=
  Chart.pairBase (g.restriction X ar) (g.quotient X ar) (g.extensionBlock X ar)

def sideIndex : g.Sides → g.Slot
  | .inl k => g.inSlot k
  | .inr (.inl k) => g.outSlot k
  | .inr (.inr k) => .inr ⟨k.1,.inr (.inr (g.inIndex (armTarget k.1) k.2.1,
      g.outIndex (armSource k.1) k.2.2))⟩

def markIndex : g.Slot → g.Sides ⊕ g.Planes
  | .inl k => .inr k
  | .inr ⟨e,.inl (i,j)⟩ => .inl (.inl ⟨e,(g.inIndex (armTarget e)).symm i,
      (g.inIndex (armSource e)).symm j⟩)
  | .inr ⟨e,.inr (.inl (i,j))⟩ => .inl (.inr (.inl ⟨e,(g.outIndex (armTarget e)).symm i,
      (g.outIndex (armSource e)).symm j⟩))
  | .inr ⟨e,.inr (.inr (i,j))⟩ => .inl (.inr (.inr ⟨e,(g.inIndex (armTarget e)).symm i,
      (g.outIndex (armSource e)).symm j⟩))

def sideEquiv : g.Sides ⊕ g.Planes ≃ g.Slot where
  toFun := Sum.elim g.sideIndex Sum.inl
  invFun := g.markIndex
  left_inv := by
    rintro ((⟨e,i,j⟩|⟨e,i,j⟩|⟨e,i,j⟩)|k) <;>
      simp [sideIndex,markIndex,inSlot,outSlot]
  right_inv := by
    rintro (k|⟨e,⟨i,j⟩|⟨i,j⟩|⟨i,j⟩⟩) <;>
      simp [sideIndex,markIndex,inSlot,outSlot]

theorem marks (X : g.Graphs L) (ar : ι → Arrows n L) :
    Sum.elim (g.sides X ar) (g.planeEntries X) = g.parameters X ar ∘ g.sideEquiv := by
  funext k
  rcases k with ((i|i|i)|i) <;> rfl

theorem marks_free [Fintype ι] (q : Problem K ar t) (hx : g.packet X = T.val) :
    AlgebraicIndependent K (Sum.elim (g.sides X ar) (g.planeEntries X)) := by
  rw [g.marks]
  have m := g.generic_parameters q.free ((rk_nonneg _).trans_eq T.property.2) q.zero
    (show preserved ar (g.packet X) from hx.symm ▸ T.property.1)
  exact m.1.comp _ g.sideEquiv.injective

end PacketChart

end ThreePlane.Exchange
