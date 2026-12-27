module

public import ThreeGlobal.PairBlocksPivot

/-!
# Arrow coordinates on a pivot chart

Changing bases at both ends of every arrow makes the two graph
differences block diagonal. Three block equations then solve for
three arrow blocks. The fourth is the only remaining equation.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix

variable {i j : Vertex} {R S : Type} [CommRing R] [CommRing S]

section Change

variable (x : Coordinates i R) (y : Coordinates j R)

/-- Express the intertwining relation in the two pivot bases. -/
def change (u : Blocks i j R) : Blocks i j R :=
  ⟨u.B, y.right * u.U * x.rightInv, y.leftInv * u.W * x.left⟩

def undo (u : Blocks i j R) : Blocks i j R :=
  ⟨u.B, y.rightInv * u.U * x.right, y.left * u.W * x.leftInv⟩

private theorem cancel_aux {P Q : Type} [Fintype P] [DecidableEq P]
    {A B : Matrix P P R} (h : A * B = 1) (C : Matrix P Q R) : A * (B * C) = C := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem undo_change (u : Blocks i j R) : undo x y (change x y u) = u := by
  apply Blocks.ext <;>
    simp only [undo, change, Matrix.mul_assoc, cancel_aux y.rightInv_right,
      cancel_aux y.left_leftInv, x.rightInv_right, x.left_leftInv, Matrix.mul_one]

theorem change_undo (u : Blocks i j R) : change x y (undo x y u) = u := by
  apply Blocks.ext <;>
    simp only [undo, change, Matrix.mul_assoc, cancel_aux y.right_rightInv,
      cancel_aux y.leftInv_left, x.right_rightInv, x.leftInv_left, Matrix.mul_one]

theorem change_relation {u : Blocks i j R} (h : u.W * x.patch.Y = y.patch.Y * u.U) :
    (change x y u).W * x.diagonal = y.diagonal * (change x y u).U := by
  have hh := congrArg (fun N => y.leftInv * N * x.rightInv) h
  simp only [Coordinates.factor, Matrix.mul_assoc, x.right_rightInv,
    Matrix.mul_one, cancel_aux y.leftInv_left] at hh
  simpa only [change, Matrix.mul_assoc] using hh

theorem undo_relation {u : Blocks i j R} (h : u.W * x.diagonal = y.diagonal * u.U) :
    (undo x y u).W * x.patch.Y = y.patch.Y * (undo x y u).U := by
  have hh := congrArg (fun N => y.left * N * x.right) h
  simp only [← x.normalize, ← y.normalize, Matrix.mul_assoc, x.rightInv_right,
    Matrix.mul_one, cancel_aux y.left_leftInv] at hh
  simpa only [undo, Matrix.mul_assoc] using hh

theorem change_map (u : Blocks i j R) (f : R →+* S) :
    change (x.map f) (y.map f) (u.map f) = (change x y u).map f := by
  simp only [change, Coordinates.right_map, Coordinates.rightInv_map, Coordinates.left_map,
    Coordinates.leftInv_map, Blocks.map, Matrix.map_mul]

end Change

/-- All six unconstrained matrix variables attached to an arrow, before
imposing the linear relation between the vertex coordinates. -/
@[ext] structure Coefficients (i j : Vertex) (R : Type) [CommRing R] where
  B : Matrix j.Dom i.Cod R
  U₁₁ : Matrix j.P i.P R
  W₁₂ : Matrix j.P i.Q R
  U₂₁ : Matrix j.H i.P R
  C : Matrix j.Q i.Q R
  K : Matrix j.H i.H R

def Coefficients.map (f : R →+* S) (c : Coefficients i j R) : Coefficients i j S :=
  ⟨c.B.map f, c.U₁₁.map f, c.W₁₂.map f, c.U₂₁.map f, c.C.map f, c.K.map f⟩

def retain (u : Blocks i j R) : Coefficients i j R :=
  ⟨u.B, u.U.toBlocks₁₁, u.W.toBlocks₁₂, u.U.toBlocks₂₁, u.W.toBlocks₂₂, u.U.toBlocks₂₂⟩

theorem retain_map (u : Blocks i j R) (f : R →+* S) :
    retain (u.map f) = (retain u).map f := rfl

variable (x : Coordinates i R) (y : Coordinates j R)

/-- Recover the three eliminated blocks from the first three equations. -/
def complete (c : Coefficients i j R) : Blocks i j R :=
  ⟨c.B, fromBlocks c.U₁₁ (c.W₁₂ * x.Z) c.U₂₁ c.K,
    fromBlocks c.U₁₁ c.W₁₂ (y.Z * c.U₂₁) c.C⟩

theorem retain_complete (c : Coefficients i j R) : retain (complete x y c) = c := rfl

/-- The full set of four equations after changing bases. -/
theorem diagonal_relation (u : Blocks i j R) :
    u.W * x.diagonal = y.diagonal * u.U ↔
      u.W.toBlocks₁₁ = u.U.toBlocks₁₁ ∧
      u.W.toBlocks₁₂ * x.Z = u.U.toBlocks₁₂ ∧
      u.W.toBlocks₂₁ = y.Z * u.U.toBlocks₂₁ ∧
      u.W.toBlocks₂₂ * x.Z = y.Z * u.U.toBlocks₂₂ := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks u.W, ← fromBlocks_toBlocks u.U]
  simp [Coordinates.diagonal, fromBlocks_multiply, fromBlocks_inj]

theorem complete_retain {u : Blocks i j R}
    (h : u.W * x.diagonal = y.diagonal * u.U) : complete x y (retain u) = u := by
  obtain ⟨h₁, h₂, h₃, _⟩ := (diagonal_relation x y u).mp h
  apply Blocks.ext
  · rfl
  · simp only [complete, retain, h₂, fromBlocks_toBlocks]
  · simp only [complete, retain, ← h₁, ← h₃, fromBlocks_toBlocks]

theorem complete_relation {c : Coefficients i j R} (h : c.C * x.Z = y.Z * c.K) :
    (complete x y c).W * x.diagonal = y.diagonal * (complete x y c).U :=
  (diagonal_relation x y _).mpr ⟨rfl, rfl, rfl, h⟩

/-- Read off the six surviving arrow blocks from a simultaneous pair. -/
def extract (M : Matrix j.Amb i.Amb R) : Coefficients i j R :=
  retain (change x y (linearize x.patch y.patch M))

/-- The inverse formula for the whole common matrix. -/
def recover (c : Coefficients i j R) : Matrix j.Amb i.Amb R :=
  assemble x.patch y.patch (undo x y (complete x y c))

theorem extract_relation {M : Matrix j.Amb i.Amb R} (h : Preserves x.patch y.patch M) :
    (extract x y M).C * x.Z = y.Z * (extract x y M).K :=
  ((diagonal_relation x y _).mp
    (change_relation x y ((preserves_iff x.patch y.patch M).mp h).2)).2.2.2

theorem preserves_recover {c : Coefficients i j R} (h : c.C * x.Z = y.Z * c.K) :
    Preserves x.patch y.patch (recover x y c) :=
  preserves_assemble _ _ _ (undo_relation x y (complete_relation x y h))

theorem extract_recover (c : Coefficients i j R) : extract x y (recover x y c) = c := by
  rw [extract, recover, linearize_assemble, change_undo, retain_complete]

theorem recover_extract {M : Matrix j.Amb i.Amb R} (h : Preserves x.patch y.patch M) :
    recover x y (extract x y M) = M := by
  have hw := change_relation x y ((preserves_iff x.patch y.patch M).mp h).2
  rw [recover, extract, complete_retain x y hw, undo_change, assemble_linearize x.patch y.patch h]

/-- The equivalence on a single arrow, with both endpoint charts fixed. -/
def arrowEquiv :
    { M : Matrix j.Amb i.Amb R // Preserves x.patch y.patch M } ≃
      { c : Coefficients i j R // c.C * x.Z = y.Z * c.K } where
  toFun M := ⟨extract x y M.val, extract_relation x y M.property⟩
  invFun c := ⟨recover x y c.val, preserves_recover x y c.property⟩
  left_inv M := Subtype.ext (recover_extract x y M.property)
  right_inv c := Subtype.ext (extract_recover x y c.val)

theorem extract_map (M : Matrix j.Amb i.Amb R) (f : R →+* S) :
    extract (x.map f) (y.map f) (M.map f) = (extract x y M).map f := by
  rw [extract, extract, Coordinates.patch_map, Coordinates.patch_map, linearize_map, change_map,
    retain_map]

end ThreePlane.Pair
