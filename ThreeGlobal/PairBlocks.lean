module

public import ThreeGlobal.PairBlocksArrow

/-!
# Simultaneous pairs on a quiver pivot chart

At every vertex take a common graph chart for the two solutions.
The shared matrices on the arrows preserve both graphs. Their
coordinates reduce, naturally over arbitrary commutative rings,
to free blocks and the homogeneous equations C Zₛ = Zₜ K.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

/-- A quiver with a choice of dimensions and pivot chart at each vertex.
The proof needs no restriction on the arrow pattern. -/
structure Diagram where
  V : Type
  A : Type
  vertex : V → Vertex
  s : A → V
  t : A → V

abbrev Diagram.source (d : Diagram) (a : d.A) := d.vertex (d.s a)
abbrev Diagram.target (d : Diagram) (a : d.A) := d.vertex (d.t a)

/-- One common matrix per arrow and two simultaneous families of graphs
on the chosen pivot open. -/
@[ext] structure Pairs (d : Diagram) (R : Type) [CommRing R] where
  graph : ∀ v : d.V, Patch (d.vertex v) R
  arrow : ∀ a : d.A, Matrix (d.target a).Amb (d.source a).Amb R
  preserves : ∀ a : d.A, Preserves (graph (d.s a)) (graph (d.t a)) (arrow a)

/-- Vertex and arrow blocks with just one matrix equation for each arrow. -/
@[ext] structure Normal (d : Diagram) (R : Type) [CommRing R] where
  coord : ∀ v : d.V, Coordinates (d.vertex v) R
  coeff : ∀ a : d.A, Coefficients (d.source a) (d.target a) R
  relation : ∀ a : d.A, (coeff a).C * (coord (d.s a)).Z = (coord (d.t a)).Z * (coeff a).K

variable {d : Diagram} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Base change uses the original matrices entry by entry. -/
def Pairs.map (f : R →+* S) (p : Pairs d R) : Pairs d S where
  graph v := (p.graph v).map f
  arrow a := (p.arrow a).map f
  preserves a := (p.preserves a).map f

def Normal.map (f : R →+* S) (p : Normal d R) : Normal d S where
  coord v := (p.coord v).map f
  coeff a := (p.coeff a).map f
  relation a := by
    have h := congrArg (fun M => M.map f) (p.relation a)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    exact h

def Pairs.normal (p : Pairs d R) : Normal d R where
  coord v := (p.graph v).coordinates
  coeff a := extract (p.graph (d.s a)).coordinates (p.graph (d.t a)).coordinates (p.arrow a)
  relation a := extract_relation _ _ (by
    rw [Patch.patch_coordinates, Patch.patch_coordinates]
    exact p.preserves a)

def Normal.pairs (p : Normal d R) : Pairs d R where
  graph v := (p.coord v).patch
  arrow a := recover (p.coord (d.s a)) (p.coord (d.t a)) (p.coeff a)
  preserves a := preserves_recover _ _ (p.relation a)

theorem Pairs.pairs_normal (p : Pairs d R) : p.normal.pairs = p := by
  apply Pairs.ext
  · exact funext fun v => (p.graph v).patch_coordinates
  · funext a
    apply recover_extract
    dsimp only [normal]
    rw [Patch.patch_coordinates, Patch.patch_coordinates]
    exact p.preserves a

theorem Normal.normal_pairs (p : Normal d R) : p.pairs.normal = p := by
  apply Normal.ext
  · exact funext fun v => (p.coord v).coordinates_patch
  · funext a
    simp only [Pairs.normal, pairs, Coordinates.coordinates_patch, extract_recover]

/-- The graph equations on the entire quiver are equivalent to the
stated block coordinates with their residual linear equations. -/
def normalEquiv (d : Diagram) (R : Type) [CommRing R] : Pairs d R ≃ Normal d R where
  toFun := Pairs.normal
  invFun := Normal.pairs
  left_inv := Pairs.pairs_normal
  right_inv := Normal.normal_pairs

theorem normalEquiv_map (f : R →+* S) (p : Pairs d R) :
    normalEquiv d S (p.map f) = (normalEquiv d R p).map f := by
  change (p.map f).normal = p.normal.map f
  apply Normal.ext
  · exact funext fun v => (p.graph v).coordinates_map f
  · funext a
    simp only [Pairs.normal, Pairs.map, Normal.map, Patch.coordinates_map, extract_map]

theorem normalEquiv_symm_map (f : R →+* S) (p : Normal d R) :
    (normalEquiv d S).symm (p.map f) = ((normalEquiv d R).symm p).map f := by
  apply (normalEquiv d S).injective
  rw [Equiv.apply_symm_apply, normalEquiv_map, Equiv.apply_symm_apply]

theorem Pairs.map_id (p : Pairs d R) : p.map (RingHom.id R) = p := rfl

theorem Pairs.map_comp (f : R →+* S) (g : S →+* T) (p : Pairs d R) :
    p.map (g.comp f) = (p.map f).map g := rfl

theorem Normal.map_id (p : Normal d R) : p.map (RingHom.id R) = p := rfl

theorem Normal.map_comp (f : R →+* S) (g : S →+* T) (p : Normal d R) :
    p.map (g.comp f) = (p.map f).map g := rfl

end ThreePlane.Pair
