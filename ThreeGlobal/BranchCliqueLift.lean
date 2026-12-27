module

public import ThreeGlobal.BranchCliqueSlots

/-!
# Reconstructing the extension matrix from pair parameters

The projected extension entry is the linear differential of the lift F.
The three other entries and F are part of the coordinates.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {a b r t : VectorZ ι n} {d d' : ArmVertex ι n → ℕ}

open Obstruction Block ThreePlane.Affine PacketChart

namespace Block.Chart

variable (g : Chart K d a) (h : Chart K d' b)

def pairParameters (x : g.Slot → L) (y : h.Slot → L)
    (B : ArrowMaps d' d L) (F : VertexMaps (h.size true) (g.size false) L) :
    g.PairSlot h → L
  | .inl (.inl i) => x i
  | .inl (.inr i) => y i
  | .inr (.inl ⟨v,i,j⟩) => F v i j
  | .inr (.inr (.inl ⟨e,i,j⟩)) =>
    (g.retract (L := L) (armTarget e) * B e * h.incl y (armSource e)) i j
  | .inr (.inr (.inr (.inl ⟨e,i,j⟩))) =>
    (g.project x (armTarget e) * B e * h.push (L := L) (armSource e)) i j
  | .inr (.inr (.inr (.inr ⟨e,i,j⟩))) =>
    (g.retract (L := L) (armTarget e) * B e * h.push (L := L) (armSource e)) i j

def pairBase (M : Family d L) (N : Family d' L) (B : ArrowMaps d' d L) :
    Index d ⊕ Index d' ⊕ ExtensionIndex d d' → L :=
  Sum.elim (values M) (Sum.elim (values N) fun i => B i.1 i.2.1 i.2.2)

def rebuild (x : g.Slot → L) (y : h.Slot → L) (F : VertexMaps (h.size true) (g.size false) L)
    (A : ArrowMaps (h.size true) (g.size true) L)
    (D : ArrowMaps (h.size false) (g.size false) L)
    (C : ArrowMaps (h.size false) (g.size true) L) : ArrowMaps d' d L := fun e =>
  let s := armSource e
  let t := armTarget e
  let E := delta (h.family y true) (g.family x false) F e
  g.incl x t * (A e * h.retract s + C e * h.project y s) +
    g.push t * (E * h.retract s + D e * h.project y s)

def pairRecover (z : g.PairSlot h → L) :
    Index d ⊕ Index d' ⊕ ExtensionIndex d d' → L :=
  let x := fun i => z (.inl (.inl i))
  let y := fun i => z (.inl (.inr i))
  let B := g.rebuild h x y
    (fun v => Matrix.of fun i j => z (.inr (.inl ⟨v,i,j⟩)))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inl ⟨e,i,j⟩))))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inr (.inl ⟨e,i,j⟩)))))
    (fun e => Matrix.of fun i j => z (.inr (.inr (.inr (.inr ⟨e,i,j⟩)))))
  pairBase (g.outer x) (h.outer y) B

def LiftEquation (x : g.Slot → L) (y : h.Slot → L)
    (B : ArrowMaps d' d L) (F : VertexMaps (h.size true) (g.size false) L) : Prop :=
  ∀ e, delta (h.family y true) (g.family x false) F e =
    g.project x (armTarget e) * B e * h.incl y (armSource e)

theorem pairRecover_parameters (x : g.Slot → L) (y : h.Slot → L)
    (B : ArrowMaps d' d L) (F : VertexMaps (h.size true) (g.size false) L)
    (lift : g.LiftEquation h x y B F) :
    g.pairRecover h (g.pairParameters h x y B F) = pairBase (g.outer x) (h.outer y) B := by
  let A := fun e => g.retract (L := L) (armTarget e) * B e * h.incl y (armSource e)
  let C := fun e => g.retract (L := L) (armTarget e) * B e * h.push (L := L) (armSource e)
  let D := fun e => g.project x (armTarget e) * B e * h.push (L := L) (armSource e)
  have eq : g.rebuild h x y F A D C = B := by
    funext e
    dsimp only [rebuild,A,D,C]
    rw [lift]
    simp only [Matrix.mul_assoc,← Matrix.mul_add,h.incl_project,Matrix.mul_one]
    simp only [← Matrix.mul_assoc,← Matrix.add_mul,g.incl_project,Matrix.one_mul]
  change pairBase (g.outer x) (h.outer y) (g.rebuild h x y F A D C) = _
  rw [eq]

end Block.Chart

end ThreePlane.Exchange
