module

public import ThreeGlobal.BranchLabelProduct
public import ThreeGlobal.RankObstructionBase

/-!
# Polynomial block charts with arbitrary ambient and subobject dimensions
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


def gr (x : g.Slot → R) : g.Graphs R :=
  fun v => Matrix.of fun i j => x (.inl ⟨v,i,j⟩)

def parts (x : g.Slot → R) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex R where
  U := Matrix.of fun i j => x (.inr ⟨b,.inl (i,j)⟩)
  W := Matrix.of fun i j => x (.inr ⟨b,.inr (.inl (i,j))⟩)
  B := Matrix.of fun i j => x (.inr ⟨b,.inr (.inr (i,j))⟩)

def outer [Algebra K R] (x : g.Slot → R) : Family d R :=
  fun e => (g.gauge (armSource e)).unarrow (g.gauge (armTarget e))
    (PacketChart.assemble (g.gr x (armSource e)) (g.gr x (armTarget e)) (g.parts x e))

def polynomials : Index d → MvPolynomial g.Slot K := values (g.outer X)

theorem eval_outer (x : g.Slot → L) :
    aeval x ∘ g.polynomials = values (g.outer x) := by
  funext ⟨b,i,j⟩
  let f := aeval (R := K) x
  let s := armSource b
  let t := armTarget b
  let A := PacketChart.assemble (g.gr X s) (g.gr X t) (g.parts (R := MvPolynomial g.Slot K) X b)
  change (((g.gauge s).unarrow (g.gauge t) A).map f) i j = _
  rw [← Gauge.unarrow_map]
  have m : A.map f = PacketChart.assemble (g.gr x s) (g.gr x t) (g.parts x b) := by
    have p (v) : (g.gr (R := MvPolynomial g.Slot K) X v).map f = g.gr x v :=
      Matrix.ext fun i j => aeval_X x _
    have q : (g.parts (R := MvPolynomial g.Slot K) X b).U.map f = (g.parts x b).U :=
      Matrix.ext fun i j => aeval_X x _
    have r : (g.parts (R := MvPolynomial g.Slot K) X b).W.map f = (g.parts x b).W :=
      Matrix.ext fun i j => aeval_X x _
    have c : (g.parts (R := MvPolynomial g.Slot K) X b).B.map f = (g.parts x b).B :=
      Matrix.ext fun i j => aeval_X x _
    simp only [A,PacketChart.assemble,fromBlocks_map,Matrix.map_sub _ (map_sub f),
      Matrix.map_add _ (map_add f),Matrix.map_mul,p,q,r,c]
  rw [m]
  rfl

def merge (x y : g.Slot → R) : g.Slot → R
  | .inr ⟨b,.inl i⟩ => y (.inr ⟨b,.inl i⟩)
  | k => x k

omit [CommRing R] in
theorem merge_map (x y : g.Slot → R) {A : Type} [CommRing A] (f : R → A) :
    f ∘ g.merge x y = g.merge (f ∘ x) (f ∘ y) := by
  funext k
  rcases k with k|⟨b,i|i⟩ <;> rfl

omit [CommRing R] in
theorem merge_self (x : g.Slot → R) : g.merge x x = x := by
  funext k
  rcases k with k|⟨b,i|i⟩ <;> rfl

def framed (x : g.Slot → L) (b : ArmArrow ι n) :=
  (g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (g.outer x b)

theorem framed_glue (x : g.Slot → L) (b : ArmArrow ι n) :
    g.framed x b = glue (g.gr x (armSource b)) (g.gr x (armTarget b)) (g.parts x b) :=
  Gauge.arrow_unarrow _ _ _

theorem kept (x : g.Slot → L) (b : ArmArrow ι n) :
    GraphCarries (g.framed x b) (g.gr x (armSource b)) (g.gr x (armTarget b)) := by
  rw [framed_glue,glue,graphCarries_blocks]
  simp

theorem extract (x : g.Slot → L) (b : ArmArrow ι n) :
    split (g.gr x (armSource b)) (g.gr x (armTarget b)) (g.framed x b) = g.parts x b := by
  rw [framed_glue]
  apply Blocks.ext <;> simp [split,glue]

end Block.Chart

end ThreePlane.Exchange
