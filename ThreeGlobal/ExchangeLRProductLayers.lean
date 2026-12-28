module

public import ThreeGlobal.ExchangeLRProductCache

/-!
# Indexing the partitions by area

One pass through the partitions constructs lists indexed by area.
The implementation using these lists agrees exactly with filtering
the full set at each multiplication. The same index serves all
multiplications in a product.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

abbrev Buckets (k m : ℕ) := Std.HashMap ℕ (List (Part k m))

def bucket (B : Buckets k m) (b : ℕ) : List (Part k m) := B.getD b []

def group (xs : List (Part k m)) : Buckets k m :=
  xs.foldr (fun v B => B.insert (size v) (v :: bucket B (size v))) ∅

theorem bucket_group (xs : List (Part k m)) (b : ℕ) :
    bucket (group xs) b = xs.filter fun v => size v = b := by
  induction xs with
  | nil => simp [bucket,group]
  | cons x xs ih =>
    have e : group (x :: xs) = (group xs).insert (size x) (x :: bucket (group xs) (size x)) :=
      rfl
    rw [e,bucket,Std.HashMap.getD_insert]
    by_cases h : size x = b
    · simp [h,ih]
    simp only [beq_iff_eq,ite_eq_right h,List.filter_cons,decide_eq_true_eq]
    exact ih

theorem bucket_sum (b : ℕ) (f : Part k m → ℕ) :
    ((bucket (group (parts k m)) b).map f).sum = ∑ v ∈ layer (states k m) b, f v := by
  rw [bucket_group]
  rfl

def liftRow (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m) : ℕ :=
  (xs.map fun x => if across x z then f x else 0).sum

theorem liftRow_eq (b : ℕ) (f : Part k m → ℕ) :
    liftRow (bucket (group (parts k m)) b) f = advance (layer (states k m) b) f :=
  funext fun z => bucket_sum b (fun x => if across x z then f x else 0)

def alternatives (y : Part k m) (h : ¬ Row y) (w : Part k m) : Prop :=
  w ≠ y ∧ Strip (cut y (last y h)) (get y (last y h)) w

instance (y : Part k m) (h : ¬ Row y) (w : Part k m) : Decidable (alternatives y h w) := by
  unfold alternatives
  infer_instance

theorem other_sum (y : Part k m) (h : ¬ Row y) (f : Part k m → ℕ) :
    (((bucket (group (parts k m)) (size y)).filter fun w => alternatives y h w).map f).sum =
      ∑ w ∈ (states k m).filter (alternatives y h), f w := by
  have e : (layer (states k m) (size y)).filter (alternatives y h) =
      (states k m).filter (alternatives y h) := by
    ext w
    simp only [layer, Finset.mem_filter]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p =>
      ⟨⟨p.1,p.2.2.1.symm.trans (strip_cut (after_last h)).1⟩,p.2⟩⟩
  rw [← e,bucket_group]
  rfl

def prepare (B : Buckets k m) (b : ℕ) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y : Part k m) : Part k m → ℕ :=
  if h : Row y then
    liftRow (bucket B b) base
  else
    let p := cut y (last y h)
    let forward := bucket B (size p + b)
    let other := (bucket B (size y)).filter fun w => alternatives y h w
    fun z => liftRow forward (prev p) z - (other.map fun w => prev w z).sum

theorem prepare_eq (b : ℕ) (base : Part k m → ℕ) (prev : Part k m → Part k m → ℕ)
    (y : Part k m) :
    prepare (group (parts k m)) b base prev y = plan (states k m) b base prev y := by
  rw [prepare,plan]
  split
  · exact liftRow_eq b _
  next h =>
    dsimp only
    rw [liftRow_eq]
    funext z
    rw [other_sum y h (fun w => prev w z)]
    rfl

def fill (B : Buckets k m) (v : State) (T : Table) (x : Part k m) : Table :=
  let f := prepare B v.degree (atPart v.data) (entry T) x
  T.insert (key x) (memo (bucket B (size x + v.degree)) f)

theorem fill_eq (v : State) :
    fill (group (parts k m)) v = record (parts k m) (states k m) v := by
  funext T x
  simp only [fill,record,bucket_group,prepare_eq,graded]

end ThreePlane.Compute.LR.Product
