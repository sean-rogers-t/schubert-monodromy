module

public import ThreeGlobal.PairFramesChain
public import ThreeGlobal.PairBlocksGaugePlane
public import ThreeGlobal.PairBlocksRank

/-!
# Gluing flag arms to the common graph chart

The ambient vertex is shared by all arms. At each vertex a fixed
coordinate system describes the two subspaces by two graphs. The same
change of coordinates at a vertex acts on every adjacent arrow.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open Matrix
variable {ι K L A B : Type} {n k : ℕ} {h : ι → Fin (n + 1) → ℕ}
  [Field K] [Field L] [Algebra K L] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

/-- The central vertex is `none`. -/
abbrev ArmVertex (ι : Type) (n : ℕ) := Option (ι × Fin (n + 1))

/-- Each arm has one final arrow in addition to its successive inclusions. -/
abbrev ArmArrow (ι : Type) (n : ℕ) := ι × Option (Fin n)

def armSource : ArmArrow ι n → ArmVertex ι n
  | (i, none) => some (i, Fin.last n)
  | (i, some j) => some (i, j.castSucc)

def armTarget : ArmArrow ι n → ArmVertex ι n
  | (_, none) => none
  | (i, some j) => some (i, j.succ)

def armDim : ArmVertex ι n → ℕ
  | none => n
  | some (_, j) => j.val

def armRank (h : ι → Fin (n + 1) → ℕ) (k : ℕ) : ArmVertex ι n → ℕ
  | none => k
  | some (i, j) => h i j

namespace ChainPair

variable (z : ChainPair h k A)

def leftAt : (v : ArmVertex ι n) → Submodule A (Fin (armDim v) → A)
  | none => z.H
  | some (i, j) => (z.left i).W j

def rightAt : (v : ArmVertex ι n) → Submodule A (Fin (armDim v) → A)
  | none => z.P
  | some (i, j) => (z.right i).W j

def matrixAt : (a : ArmArrow ι n) →
    Matrix (Fin (armDim (armTarget a))) (Fin (armDim (armSource a))) A
  | (i, none) => (z.ar i).terminal
  | (i, some j) => (z.ar i).step j

theorem good_leftAt (v : ArmVertex ι n) : Good (armRank h k v) (z.leftAt v) := by
  rcases v with _ | ⟨i, j⟩
  · exact z.goodH
  exact (z.left i).good j

theorem good_rightAt (v : ArmVertex ι n) : Good (armRank h k v) (z.rightAt v) := by
  rcases v with _ | ⟨i, j⟩
  · exact z.goodP
  exact (z.right i).good j

theorem carries_leftAt (a : ArmArrow ι n) :
    Carries (z.matrixAt a) (z.leftAt (armSource a)) (z.leftAt (armTarget a)) := by
  rcases a with ⟨i, _ | j⟩
  · exact (z.left i).terminal
  exact (z.left i).step j

theorem carries_rightAt (a : ArmArrow ι n) :
    Carries (z.matrixAt a) (z.rightAt (armSource a)) (z.rightAt (armTarget a)) := by
  rcases a with ⟨i, _ | j⟩
  · exact (z.right i).terminal
  exact (z.right i).step j

theorem leftAt_map (f : A →+* B) (v : ArmVertex ι n) :
    (z.map f).leftAt v = extend f (z.leftAt v) := by
  rcases v with _ | ⟨i, j⟩ <;> rfl

theorem rightAt_map (f : A →+* B) (v : ArmVertex ι n) :
    (z.map f).rightAt v = extend f (z.rightAt v) := by
  rcases v with _ | ⟨i, j⟩ <;> rfl

theorem matrixAt_map (f : A →+* B) (a : ArmArrow ι n) :
    (z.map f).matrixAt a = (z.matrixAt a).map f := by
  rcases a with ⟨i, _ | j⟩ <;> rfl

theorem ext_at {x y : ChainPair h k A} (hl : ∀ v, x.leftAt v = y.leftAt v)
    (hr : ∀ v, x.rightAt v = y.rightAt v)
    (hm : ∀ a, x.matrixAt a = y.matrixAt a) : x = y := by
  refine ext_data ?_ (hl none) (hr none)
    (fun i => funext fun j => hl (some (i, j))) (fun i => funext fun j => hr (some (i, j)))
  exact funext fun i => Arrows.ext (funext fun j => hm (i, some j)) (hm (i, none))

end ChainPair

/-- A fixed chart at each vertex, centered at the two prescribed subspaces. -/
structure ArmAtlas (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (z : ChainPair h k L) where
  gauge : ∀ v : ArmVertex ι n, Gauge K (armDim v) (armRank h k v)
  ref : ∀ v, (gauge v).At (z.leftAt v) (z.rightAt v)

namespace ArmAtlas

variable {z : ChainPair h k L} (a : ArmAtlas K z)

/-- The quiver with the chosen dimensions and pivot indices at its vertices. -/
abbrev diagram : Diagram where
  V := ArmVertex ι n
  A := ArmArrow ι n
  vertex v := (a.gauge v).vertex
  s := armSource
  t := armTarget

instance [Fintype ι] : Fintype a.diagram.V := inferInstanceAs (Fintype (ArmVertex ι n))

instance [Fintype ι] : Fintype a.diagram.A := inferInstanceAs (Fintype (ArmArrow ι n))

/-- If a pair of graphs describes the two subspaces at each vertex, the
chosen matrices preserve the graphs in the common coordinates. -/
def assemble (p : ChainPair h k A) (q : ∀ v, Patch (a.gauge v).vertex A)
    (hl : ∀ v, (a.gauge v).plane (q v).X = p.leftAt v)
    (hr : ∀ v, (a.gauge v).plane ((q v).X + (q v).Y) = p.rightAt v) :
    Pairs a.diagram A where
  graph := q
  arrow b := (a.gauge (armSource b)).arrow (a.gauge (armTarget b)) (p.matrixAt b)
  preserves b := by
    constructor
    · apply (Gauge.carries_iff _ _ _ _ _).mp
      rw [hl, hl]
      exact p.carries_leftAt b
    · apply (Gauge.carries_iff _ _ _ _ _).mp
      rw [hr, hr]
      exact p.carries_rightAt b

/-- The reference pair in the diagram chart. -/
def pair : Pairs a.diagram L :=
  a.assemble z (fun v => (a.ref v).patch) (fun v => (a.ref v).left) (fun v => (a.ref v).right)

theorem centered : Centered a.pair := fun v => (a.ref v).rank

section Unpack

variable (p : Pairs a.diagram A)

def leftPlane (v : ArmVertex ι n) : Submodule A (Fin (armDim v) → A) :=
  (a.gauge v).plane (p.graph v).X

def rightPlane (v : ArmVertex ι n) : Submodule A (Fin (armDim v) → A) :=
  (a.gauge v).plane ((p.graph v).X + (p.graph v).Y)

def arrowMatrix (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) A :=
  (a.gauge (armSource b)).unarrow (a.gauge (armTarget b)) (p.arrow b)

theorem arrow_left (b : ArmArrow ι n) : Carries (a.arrowMatrix p b)
    (a.leftPlane p (armSource b)) (a.leftPlane p (armTarget b)) := by
  rw [leftPlane, leftPlane, arrowMatrix, Gauge.carries_iff, Gauge.arrow_unarrow]
  exact (p.preserves b).1

theorem arrow_right (b : ArmArrow ι n) : Carries (a.arrowMatrix p b)
    (a.rightPlane p (armSource b)) (a.rightPlane p (armTarget b)) := by
  rw [rightPlane, rightPlane, arrowMatrix, Gauge.carries_iff, Gauge.arrow_unarrow]
  exact (p.preserves b).2

/-- Undo all changes of coordinates, retaining the common central planes. -/
def toChains : ChainPair h k A where
  ar i := ⟨fun j => a.arrowMatrix p (i, some j), a.arrowMatrix p (i, none)⟩
  H := a.leftPlane p none
  P := a.rightPlane p none
  goodH := (a.gauge none).good _
  goodP := (a.gauge none).good _
  left i :=
    { W := fun j => a.leftPlane p (some (i, j))
      good := fun j => (a.gauge (some (i, j))).good _
      step := fun j => a.arrow_left p (i, some j)
      terminal := a.arrow_left p (i, none) }
  right i :=
    { W := fun j => a.rightPlane p (some (i, j))
      good := fun j => (a.gauge (some (i, j))).good _
      step := fun j => a.arrow_right p (i, some j)
      terminal := a.arrow_right p (i, none) }

theorem toChains_leftAt (v : ArmVertex ι n) :
    (a.toChains p).leftAt v = a.leftPlane p v := by
  rcases v with _ | ⟨i, j⟩ <;> rfl

theorem toChains_rightAt (v : ArmVertex ι n) :
    (a.toChains p).rightAt v = a.rightPlane p v := by
  rcases v with _ | ⟨i, j⟩ <;> rfl

theorem toChains_matrixAt (b : ArmArrow ι n) :
    (a.toChains p).matrixAt b = a.arrowMatrix p b := by
  rcases b with ⟨i, _ | j⟩ <;> rfl

theorem toChains_map (f : A →ₐ[K] B) :
    a.toChains (p.map f.toRingHom) = (a.toChains p).map f.toRingHom := by
  apply ChainPair.ext_at
  · intro v
    rw [ChainPair.leftAt_map, toChains_leftAt, toChains_leftAt]
    exact (a.gauge v).plane_map (p.graph v).X f
  · intro v
    rw [ChainPair.rightAt_map, toChains_rightAt, toChains_rightAt]
    have he := (a.gauge v).plane_map ((p.graph v).X + (p.graph v).Y) f
    rw [Matrix.map_add _ (map_add f)] at he
    exact he
  · intro b
    rw [ChainPair.matrixAt_map, toChains_matrixAt, toChains_matrixAt]
    exact (a.gauge (armSource b)).unarrow_map (a.gauge (armTarget b)) (p.arrow b) f

theorem toChains_injective : Function.Injective (a.toChains (A := A)) := by
  intro p q he
  apply Pairs.ext
  · funext v
    have hl := congrArg (fun z => ChainPair.leftAt z v) he
    have hr := congrArg (fun z => ChainPair.rightAt z v) he
    rw [toChains_leftAt, toChains_leftAt, leftPlane, leftPlane] at hl
    rw [toChains_rightAt, toChains_rightAt, rightPlane, rightPlane] at hr
    have hx := (a.gauge v).plane_injective A hl
    have hy := (a.gauge v).plane_injective A hr
    rw [hx] at hy
    exact Patch.ext hx (add_left_cancel hy)
  · funext b
    have hm := congrArg (fun z => ChainPair.matrixAt z b) he
    rw [toChains_matrixAt, toChains_matrixAt, arrowMatrix, arrowMatrix] at hm
    have h := congrArg ((a.gauge (armSource b)).arrow (a.gauge (armTarget b))) hm
    simpa only [Gauge.arrow_unarrow] using h

end Unpack

theorem toChains_assemble (p : ChainPair h k A) (q : ∀ v, Patch (a.gauge v).vertex A)
    (hl : ∀ v, (a.gauge v).plane (q v).X = p.leftAt v)
    (hr : ∀ v, (a.gauge v).plane ((q v).X + (q v).Y) = p.rightAt v) :
    a.toChains (a.assemble p q hl hr) = p := by
  apply ChainPair.ext_at
  · intro v
    rw [toChains_leftAt]
    exact hl v
  · intro v
    rw [toChains_rightAt]
    exact hr v
  · intro b
    rw [toChains_matrixAt]
    exact Gauge.unarrow_arrow _ _ _

theorem toChains_pair : a.toChains a.pair = z :=
  a.toChains_assemble _ _ _ _

end ArmAtlas

end ThreePlane.Pair
