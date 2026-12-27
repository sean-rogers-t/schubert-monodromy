module

public import ThreeGlobal.TileJet

/-!
# Constructing polynomial flags by a rectangular packing

Each flag orders the coordinate axes. In its ordering the pivots are
among the first k axes. A normal entry to the incidence pairs a pivot
column with a later nonpivot row. Assign each such pair of axes to its
flag. The other entries can vary separately by flag-preserving changes
of columns or by varying the allowed entries in a frame.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Tile

open ThreePlane.Frame ThreePlane.Pair Matrix MvPolynomial

variable {K ι A : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- Pairs of axes charged to different flags are disjoint. -/
def Packing (k : ℕ) (σ : ι → Equiv.Perm (Fin n)) (owner : Fin n → Fin n → ι) : Prop :=
  ∀ i q c, k ≤ (σ i q).val → (σ i c).val < k → c < q →
    owner (σ i q) (σ i c) = i

def Pivots [Fintype ι] (s : Shape a n m) (σ : ι → Equiv.Perm (Fin n)) : Prop :=
  ∀ i (c : Fin n) (j : Fin k), c.val + 1 = (mark s i j).val → (σ i c).val < k

def perm (A : Type) [CommRing A] (u : Equiv.Perm (Fin n)) : Mat A n :=
  Matrix.of fun r c => if r = u c then 1 else 0

theorem mul_perm [CommRing A] (u : Equiv.Perm (Fin n)) (M : Mat A n) (r c : Fin n) :
    (M * perm A u) r c = M r (u c) := by
  simp [perm, Matrix.mul_apply]

theorem perm_mul [CommRing A] (u : Equiv.Perm (Fin n)) (M : Mat A n) (r c : Fin n) :
    (perm A u * M) r c = M (u.symm r) c := by
  simp [perm, Matrix.mul_apply, ← Equiv.symm_apply_eq]

theorem unit_perm [CommRing A] (u : Equiv.Perm (Fin n)) : IsUnit (perm A u) := by
  refine ⟨⟨perm A u,perm A u.symm,?_,?_⟩,rfl⟩ <;> ext i j <;>
    rw [mul_perm] <;> simp [perm,Matrix.one_apply]

theorem origin_perm (u : Equiv.Perm (Fin n)) :
    origin (perm (R K ι n) u) = perm K u := by
  ext i j
  simp [origin,perm,apply_ite]

theorem jet_perm (t : Coord ι n) (u : Equiv.Perm (Fin n)) :
    jet t (perm (R K ι n) u) = 0 := by
  ext i j
  by_cases h : i = u j <;> simp [jet,perm,h]

variable (K : Type) [Field K] (k : ℕ) (σ : ι → Equiv.Perm (Fin n)) (o : Fin n → Fin n → ι)

def shared : Mat (R K ι n) n :=
  Matrix.of fun r s => X (o r s, (σ (o r s)).symm s, r)

def residual (i : ι) : Mat (R K ι n) n :=
  input K i - shared K σ o * perm (R K ι n) (σ i)

def localFlag (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun r c => if k ≤ r.val ∧ (σ i c).val < k then 0 else residual K σ o i r c

def localColumn (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun q c => if k ≤ (σ i q).val ∧ (σ i c).val < k
    then residual K σ o i (σ i q) c else 0

def flag (i : ι) : Mat (R K ι n) n :=
  perm _ (σ i) + localFlag K k σ o i

def column (i : ι) : Mat (R K ι n) n :=
  1 + localColumn K k σ o i

def family (i : ι) : Mat (R K ι n) n :=
  (1 + shared K σ o) * flag K k σ o i * column K k σ o i

theorem linear_part (i : ι) :
    shared K σ o * perm _ (σ i) + localFlag K k σ o i +
      perm _ (σ i) * localColumn K k σ o i = input K i := by
  ext r c
  rw [Matrix.add_apply, Matrix.add_apply, perm_mul]
  simp only [localFlag,localColumn, Matrix.of_apply, Equiv.apply_symm_apply,
    residual,Matrix.sub_apply]
  split <;> abel

theorem shared_zero : origin (shared K σ o) = 0 := by
  ext r c
  simp [origin,shared]

theorem residual_zero (i : ι) (r c : Fin n) :
    constantCoeff (residual K σ o i r c) = 0 := by
  simp [residual, mul_perm, input,shared]

theorem local_zero (i : ι) : origin (localFlag K k σ o i) = 0 := by
  ext r c
  simp only [origin,localFlag, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
  split
  · exact map_zero _
  · exact residual_zero _ _ _ _ _ _

theorem column_zero (i : ι) : origin (localColumn K k σ o i) = 0 := by
  ext r c
  simp only [origin,localColumn, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
  split
  · exact residual_zero _ _ _ _ _ _
  · exact map_zero _

theorem family_zero (i : ι) : origin (family K k σ o i) = perm K (σ i) := by
  simp only [family,flag,column,origin_mul,origin_add,origin_one,origin_perm,
    shared_zero,local_zero,column_zero, add_zero, Matrix.one_mul,Matrix.mul_one]

theorem family_jet (t : Coord ι n) (i : ι) :
    jet t (family K k σ o i) = jet t (input K i) := by
  rw [← linear_part K k σ o i]
  simp only [family,flag,column,jet_mul,jet_add,jet_one,jet_perm,origin_mul,
    origin_add,origin_one,origin_perm,shared_zero,local_zero,column_zero,
    add_zero, zero_add, Matrix.mul_zero, Matrix.one_mul,Matrix.mul_one]

variable {k σ o}

theorem upper (hp : Packing k σ o) (i r c) (h : c < r) :
    column K k σ o i r c = 0 := by
  have hn : r ≠ c := ne_of_gt h
  rw [column,Matrix.add_apply, Matrix.one_apply, ite_eq_right hn, zero_add,localColumn,
    Matrix.of_apply]
  split
  next he =>
    rw [residual, Matrix.sub_apply,mul_perm,shared,Matrix.of_apply,hp i r c he.1 he.2 h,
      Equiv.symm_apply_apply]
    exact sub_self _
  · rfl

theorem pivot [Fintype ι] {a : ι → Fin k → ℕ} {s : Shape a n m} (hp : Pivots s σ) (i : ι) (c : Fin n)
    (h : ∃ j, c.val + 1 = (mark s i j).val) (o : Fin n → Fin n → ι)
    (r : Fin n) (hr : k ≤ r.val) : flag K k σ o i r c = 0 := by
  obtain ⟨j,hj⟩ := h
  have hlt := hp i c j hj
  have hne : r ≠ σ i c := fun he => (Nat.not_lt.mpr hr) (he.symm ▸ hlt)
  simp [flag,perm,localFlag,hne,hr,hlt]

end ThreePlane.Profile.Tile
