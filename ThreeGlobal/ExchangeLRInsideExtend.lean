module

public import ThreeGlobal.ExchangeLRInsidePath

/-!
# Completing a chain to a square flag matrix

Carry the previous basis along the next arrow and fill all remaining
columns with fresh entries. This construction is polynomial. Specialize
each internal step to the identity columns and the last step to any
chosen square matrix to see that the completed flag entries are free.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR

variable {ι R S : Type} [CommRing R] [CommRing S] {n a b : ℕ}
    {d : ArmVertex ι n → ℕ}

def fill (M : MatrixC b a R) (B : MatrixC a a R) (C : MatrixC b b R) : MatrixC b b R :=
  Matrix.of fun i j => if h : j.val < a then (M * B) i ⟨j.val,h⟩ else C i j

def trim (a : ℕ) (C : MatrixC b b R) : MatrixC b a R :=
  Matrix.of fun i j => if h : j.val < b then C i ⟨j.val,h⟩ else 0

theorem fill_trim (a : ℕ) (C : MatrixC b b R) : fill (trim a C) 1 C = C := by
  ext i j
  simp only [fill,of_apply,Matrix.mul_one]
  split
  · simp only [trim,of_apply,j.isLt,↓reduceDIte,Fin.eta]
  rfl

theorem fill_map (f : R →+* S) (M : MatrixC b a R) (B : MatrixC a a R)
    (C : MatrixC b b R) :
    (fill M B C).map f = fill (M.map f) (B.map f) (C.map f) := by
  ext i j
  simp only [fill,of_apply,map_apply,← Matrix.map_mul]
  split <;> rfl

theorem fill_col (M : MatrixC b a R) (B : MatrixC a a R)
    (C : MatrixC b b R) (p : Fin b) (h : p.val < a) :
    (fill M B C).col p = M *ᵥ B.col ⟨p.val,h⟩ := by
  funext i
  change (if hh : p.val < a then (M * B) i ⟨p.val,hh⟩ else C i p) = _
  rw [dite_eq_left h]
  rfl

abbrev Slots (d : ArmVertex ι n → ℕ) :=
  Block.Index d ⊕ Σ b : ArmArrow ι n, Fin (d (armTarget b)) × Fin (d (armTarget b))

def arrows (x : Slots d → R) : Block.Family d R :=
  fun b => Matrix.of fun i j => x (.inl ⟨b,i,j⟩)

def extra (x : Slots d → R) (b : ArmArrow ι n) :
    MatrixC (d (armTarget b)) (d (armTarget b)) R :=
  Matrix.of fun i j => x (.inr ⟨b,i,j⟩)

abbrev pad (x : Slots d → R) (i : ι) (j : Fin n) :
    MatrixC (Size d i j.succ) (Size d i j.succ) R := extra x (i,some j)

abbrev lastPad (x : Slots d → R) (i : ι) : MatrixC (d none) (d none) R :=
  extra x (i,none)

def frame (x : Slots d → R) (i : ι) (j : Fin (n+1)) :
    MatrixC (Size d i j) (Size d i j) R :=
  Fin.induction (motive := fun t => MatrixC (Size d i t) (Size d i t) R) 1
    (fun t B => fill (step (arrows x) i t) B (pad x i t)) j

theorem frame_step (x : Slots d → R) (i : ι) (j : Fin n) :
    frame x i j.succ = fill (step (arrows x) i j) (frame x i j.castSucc) (pad x i j) :=
  by rw [frame,Fin.induction_succ]; rfl

def full (x : Slots d → R) (i : ι) : MatrixC (d none) (d none) R :=
  fill (finish (arrows x) i) (frame x i (Fin.last n)) (lastPad x i)

theorem frame_map (f : R →+* S) (x : Slots d → R) (i : ι) (j : Fin (n+1)) :
    (frame x i j).map f = frame (f ∘ x) i j := by
  induction j using Fin.induction with
  | zero =>
    change (1 : MatrixC (Size d i 0) (Size d i 0) R).map f = 1
    ext j k
    simp [Matrix.one_apply,apply_ite f]
  | succ j ih =>
    rw [frame_step,frame_step,fill_map,ih]
    rfl

theorem full_map (f : R →+* S) (x : Slots d → R) (i : ι) :
    (full x i).map f = full (f ∘ x) i := by
  rw [full,full,fill_map,frame_map]
  rfl

def goal (F : ι → MatrixC (d none) (d none) R) (b : ArmArrow ι n) :
    MatrixC (d (armTarget b)) (d (armTarget b)) R :=
  match b with
  | (i,none) => F i
  | (_,some _) => 1

def special (F : ι → MatrixC (d none) (d none) R) : Slots d → R
  | .inl ⟨b,i,j⟩ => trim (d (armSource b)) (goal F b) i j
  | .inr ⟨b,i,j⟩ => goal F b i j

theorem frame_special (F : ι → MatrixC (d none) (d none) R) (i : ι) (j : Fin (n+1)) :
    frame (special F) i j = 1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [frame_step,ih]
    exact fill_trim (Size d i j.castSucc) (1 : MatrixC (Size d i j.succ) (Size d i j.succ) R)

theorem full_special (F : ι → MatrixC (d none) (d none) R) (i : ι) :
    full (special F) i = F i := by
  rw [full,frame_special]
  exact fill_trim (Size d i (Fin.last n)) (F i)

end ThreePlane.Exchange.Algorithm.Inside
