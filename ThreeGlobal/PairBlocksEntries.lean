module

public import ThreeGlobal.PairBlocks

/-!
# Free variables and the linear system of the pair chart

Use a separate index for every independent entry, including the
entries of the invertible pivot blocks. Their determinants are the
only open conditions. The other variables are the entries of Z.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

abbrev VertexIndex (i : Vertex) :=
  (i.Cod × i.Dom) ⊕ (i.P × i.P) ⊕ (i.P × i.H) ⊕ (i.Q × i.P)

abbrev ArrowIndex (i j : Vertex) :=
  (j.Dom × i.Cod) ⊕ (j.P × i.P) ⊕ (j.P × i.Q) ⊕ (j.H × i.P) ⊕ (j.Q × i.Q) ⊕ (j.H × i.H)

/-- Independent parameters on the coefficient space, before inverting the pivots. -/
abbrev FreeIndex (d : Diagram) :=
  (Σ v : d.V, VertexIndex (d.vertex v)) ⊕ (Σ a : d.A, ArrowIndex (d.source a) (d.target a))

/-- One variable for each Schur complement entry. -/
abbrev ZIndex (d : Diagram) := Σ v : d.V, (d.vertex v).Q × (d.vertex v).H

/-- Matrix entries of the remaining arrow equations. -/
abbrev EqIndex (d : Diagram) := Σ a : d.A, (d.target a).Q × (d.source a).H

variable {d : Diagram} {R S : Type} [CommRing R] [CommRing S]

def Normal.freeEntry (p : Normal d R) : FreeIndex d → R
  | .inl ⟨v, .inl (i,j)⟩ => (p.coord v).X i j
  | .inl ⟨v, .inr (.inl (i,j))⟩ => (p.coord v).D.val i j
  | .inl ⟨v, .inr (.inr (.inl (i,j)))⟩ => (p.coord v).E i j
  | .inl ⟨v, .inr (.inr (.inr (i,j)))⟩ => (p.coord v).F i j
  | .inr ⟨a, .inl (i,j)⟩ => (p.coeff a).B i j
  | .inr ⟨a, .inr (.inl (i,j))⟩ => (p.coeff a).U₁₁ i j
  | .inr ⟨a, .inr (.inr (.inl (i,j)))⟩ => (p.coeff a).W₁₂ i j
  | .inr ⟨a, .inr (.inr (.inr (.inl (i,j))))⟩ => (p.coeff a).U₂₁ i j
  | .inr ⟨a, .inr (.inr (.inr (.inr (.inl (i,j)))))⟩ => (p.coeff a).C i j
  | .inr ⟨a, .inr (.inr (.inr (.inr (.inr (i,j)))))⟩ => (p.coeff a).K i j

def Normal.zEntry (p : Normal d R) (i : ZIndex d) : R := (p.coord i.1).Z i.2.1 i.2.2

def pivotBlock (u : FreeIndex d → R) (v : d.V) :
    Matrix (d.vertex v).P (d.vertex v).P R :=
  Matrix.of fun i j => u (.inl ⟨v, .inr (.inl (i,j))⟩)

def zBlock (z : ZIndex d → R) (v : d.V) : Matrix (d.vertex v).Q (d.vertex v).H R :=
  Matrix.of fun i j => z ⟨v,i,j⟩

def arrowBlocks (u : FreeIndex d → R) (a : d.A) : Coefficients (d.source a) (d.target a) R where
  B := Matrix.of fun i j => u (.inr ⟨a, .inl (i,j)⟩)
  U₁₁ := Matrix.of fun i j => u (.inr ⟨a, .inr (.inl (i,j))⟩)
  W₁₂ := Matrix.of fun i j => u (.inr ⟨a, .inr (.inr (.inl (i,j)))⟩)
  U₂₁ := Matrix.of fun i j => u (.inr ⟨a, .inr (.inr (.inr (.inl (i,j))))⟩)
  C := Matrix.of fun i j => u (.inr ⟨a, .inr (.inr (.inr (.inr (.inl (i,j)))))⟩)
  K := Matrix.of fun i j => u (.inr ⟨a, .inr (.inr (.inr (.inr (.inr (i,j)))))⟩)

/-- The open coefficient space, with one invertible matrix per vertex. -/
abbrev Free (d : Diagram) (R : Type) [CommRing R] :=
  {u : FreeIndex d → R // ∀ v, IsUnit (pivotBlock u v)}

def Normal.free (p : Normal d R) : Free d R :=
  ⟨p.freeEntry, fun v => (p.coord v).D.isUnit⟩

theorem Normal.freeEntry_map (f : R →+* S) (p : Normal d R) :
    (p.map f).freeEntry = f ∘ p.freeEntry := by
  funext x
  rcases x with ⟨v, x | x | x | x⟩ | ⟨a, x | x | x | x | x | x⟩ <;> rfl

theorem Normal.zEntry_map (f : R →+* S) (p : Normal d R) :
    (p.map f).zEntry = f ∘ p.zEntry := rfl

def vertexBlocks (u : Free d R) (z : ZIndex d → R) (v : d.V) :
    Coordinates (d.vertex v) R where
  X := Matrix.of fun i j => u.val (.inl ⟨v, .inl (i,j)⟩)
  D := (u.property v).unit
  E := Matrix.of fun i j => u.val (.inl ⟨v, .inr (.inr (.inl (i,j)))⟩)
  F := Matrix.of fun i j => u.val (.inl ⟨v, .inr (.inr (.inr (i,j)))⟩)
  Z := zBlock z v

/-- With the coefficients fixed, the residual equations are linear in Z. -/
def residual (u : FreeIndex d → R) : (ZIndex d → R) →ₗ[R] (EqIndex d → R) where
  toFun z j :=
    ((arrowBlocks u j.1).C * zBlock z (d.s j.1) -
      zBlock z (d.t j.1) * (arrowBlocks u j.1).K) j.2.1 j.2.2
  map_add' z w := by
    have hz (v) : zBlock (d := d) (z + w) v = zBlock z v + zBlock w v := rfl
    funext j
    dsimp only [Pi.add_apply]
    rw [hz, hz, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    abel
  map_smul' a z := by
    have hz (v) : zBlock (d := d) (a • z) v = a • zBlock z v := rfl
    funext j
    rw [hz, hz, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rfl

theorem residual_map (f : R →+* S) (u : FreeIndex d → R) (z : ZIndex d → R) (j : EqIndex d) :
    f (residual u z j) = residual (f ∘ u) (f ∘ z) j := by
  change (((arrowBlocks u j.1).C * zBlock z (d.s j.1) -
      zBlock z (d.t j.1) * (arrowBlocks u j.1).K).map f) j.2.1 j.2.2 = _
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]
  rfl

theorem residual_zero_iff (u : FreeIndex d → R) (z : ZIndex d → R) :
    residual u z = 0 ↔ ∀ a, (arrowBlocks u a).C * zBlock z (d.s a) =
      zBlock z (d.t a) * (arrowBlocks u a).K := by
  constructor
  · intro h a
    exact sub_eq_zero.mp (Matrix.ext fun i j => congrFun h ⟨a,i,j⟩)
  · intro h
    funext j
    simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, h, sub_self, Matrix.zero_apply,
      Pi.zero_apply]

theorem Normal.residual_zero (p : Normal d R) : residual p.freeEntry p.zEntry = 0 :=
  (residual_zero_iff _ _).mpr p.relation

def fromEntries (u : Free d R) (z : ZIndex d → R) (h : residual u.val z = 0) : Normal d R where
  coord := vertexBlocks u z
  coeff := arrowBlocks u.val
  relation := (residual_zero_iff _ _).mp h

theorem fromEntries_free (u : Free d R) (z : ZIndex d → R) (h : residual u.val z = 0) :
    (fromEntries u z h).freeEntry = u.val := by
  funext x
  rcases x with ⟨v, x | x | x | x⟩ | ⟨a, x | x | x | x | x | x⟩ <;> rfl

theorem fromEntries_z (u : Free d R) (z : ZIndex d → R) (h : residual u.val z = 0) :
    (fromEntries u z h).zEntry = z := rfl

theorem Normal.fromEntries_eq (p : Normal d R) :
    fromEntries p.free p.zEntry p.residual_zero = p := by
  apply Normal.ext
  · funext v
    apply Coordinates.ext
    · rfl
    · exact Units.ext rfl
    · rfl
    · rfl
    · rfl
  · rfl

theorem Normal.entry_ext {p q : Normal d R} (hu : p.freeEntry = q.freeEntry)
    (hz : p.zEntry = q.zEntry) : p = q := by
  have hf : p.free = q.free := Subtype.ext hu
  rw [← p.fromEntries_eq, ← q.fromEntries_eq]
  congr 1

/-- Splitting into the open coefficient space and the kernel over each point. -/
def entriesEquiv (d : Diagram) (R : Type) [CommRing R] :
    Normal d R ≃ Σ u : Free d R, ↥(residual u.val).ker where
  toFun p := ⟨p.free, p.zEntry, p.residual_zero⟩
  invFun p := fromEntries p.1 p.2.val p.2.property
  left_inv := Normal.fromEntries_eq
  right_inv := by
    rintro ⟨u, z, h⟩
    change residual u.val z = 0 at h
    apply Sigma.ext
    · exact Subtype.ext (fromEntries_free _ _ _)
    · refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
      intro w
      change w ∈ (residual (fromEntries u z h).freeEntry).ker ↔ w ∈ (residual u.val).ker
      rw [fromEntries_free]

end ThreePlane.Pair
