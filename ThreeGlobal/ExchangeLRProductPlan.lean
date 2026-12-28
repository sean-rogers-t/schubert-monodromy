module

public import ThreeGlobal.ExchangeLRProductEliminate

/-!
# Preparing a multiplication row

The output coefficients of a given row all have the same area. The
first sum needs only inputs of one area, and the second needs exactly
the other horizontal extensions. Filter both lists once, outside the
loop over output partitions. Inside that loop only adjacent rows have
to be compared.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

def across (x z : Part k m) : Prop :=
  (∀ i, get x i ≤ get z i) ∧ ∀ i, ∀ h : i.val+1 < k, get z ⟨i.val+1,h⟩ ≤ get x i

instance (x z : Part k m) : Decidable (across x z) := by unfold across; infer_instance

theorem strip_iff (x z : Part k m) (d : ℕ) :
    Strip x d z ↔ size x + d = size z ∧ across x z := by
  refine ⟨fun h => ⟨h.1,h.2.1,fun i hi => h.2.2 i ⟨i.val+1,hi⟩ (Nat.lt_succ_self _)⟩,?_⟩
  rintro ⟨ar,le,adj⟩
  refine ⟨ar,le,fun i j h => ?_⟩
  have hi : i.val+1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt h) j.isLt
  exact (mono z (show (⟨i.val+1,hi⟩ : Fin k) ≤ j from h)).trans (adj i hi)

def layer (S : Finset (Part k m)) (b : ℕ) := S.filter fun v => size v = b

def advance (U : Finset (Part k m)) (f : Part k m → ℕ) (z : Part k m) :=
  ∑ v ∈ U, if across v z then f v else 0

theorem advance_eq (S : Finset (Part k m)) (f : Part k m → ℕ) {z : Part k m} {b d : ℕ}
    (ar : b + d = size z) :
    advance (layer S b) f z = ∑ v ∈ S, if Strip v d z then f v else 0 := by
  rw [advance,layer,Finset.sum_filter]
  simp only [strip_iff,← ar, Nat.add_right_cancel_iff, ite_and]

/-- Return a closure with its source and correction sets already selected. -/
def plan (S : Finset (Part k m)) (b : ℕ) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y : Part k m) : Part k m → ℕ :=
  if h : Row y then
    advance (layer S b) base
  else
    let r := last y h
    let p := cut y r
    let forward := layer S (size p + b)
    let other := S.filter fun w => w ≠ y ∧ Strip p (get y r) w
    fun z => advance forward (prev p) z - ∑ w ∈ other, prev w z

theorem plan_eq (S : Finset (Part k m)) (b : ℕ) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y z : Part k m) (ar : size y + b = size z) :
    plan S b base prev y z = update S base prev y z := by
  rw [plan,update]
  split
  · exact advance_eq S base ((Nat.add_comm _ _).trans ar)
  next h =>
    have hu := (strip_cut (after_last h)).1
    dsimp only
    rw [advance_eq S _ (d := get y (last y h)) (by omega), Finset.sum_filter]

def emptyPart (k m : ℕ) : Part k m :=
  ofRows (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le m)

theorem size_emptyPart (k m : ℕ) : size (emptyPart k m) = 0 :=
  Finset.sum_eq_zero (fun _ _ => rfl)

theorem empty_iff (x : Part k m) : x = emptyPart k m ↔ size x = 0 := by
  refine ⟨fun e => e ▸ size_emptyPart k m, fun h => get_injective (funext fun i => ?_)⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := get x) (fun j _ => Nat.zero_le _)).mp h i (Finset.mem_univ i)

theorem strip_zero (x z : Part k m) : Strip x 0 z ↔ x = z := by
  constructor
  · intro h
    apply get_injective
    funext i
    exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun j _ => h.2.1 j)).mp h.1) i (Finset.mem_univ i)
  rintro rfl
  exact ⟨rfl,fun _ => le_rfl,fun _ _ h => mono x h.le⟩

/-- The first input needs just one nonzero coefficient. -/
theorem product_single (F : Factor k m) (x z : Part k m) :
    product [x] z = if x = z then 1 else 0 := by
  rw [split_one F [] x z, Finset.sum_eq_single (emptyPart k m)]
  · rw [product_nil, size_emptyPart, ite_eq_left rfl, one_mul,
      binary_comm, binary_row _ _ _ (fun _ _ => rfl), size_emptyPart]
    simp only [strip_zero]
  · intro w _ h
    rw [product_nil,ite_eq_right (mt (empty_iff w).mpr h),zero_mul]
  simp

end ThreePlane.Compute.LR.Product
