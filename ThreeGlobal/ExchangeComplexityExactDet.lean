module

public import ThreeGlobal.ExchangeComplexityExactPairCount

/-!
# Simultaneous LR coefficients modulo full columns

The builds store only pairs of inputs with final row zero, including the
empty shape in rank zero. Every lookup translates the output by the number
of full columns removed from the two inputs. The resulting tensor requires
at most (2k+1)W³ visits for W the number of partitions with one fewer row.
All lookups retain the original immediate decisions and bucket ordering.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Det

open Exact (below below_succ)

variable {k m : ℕ}

def seeds (I : Index k m) : List (Part k m) :=
  I.items.filter fun p => below (k-1+1) p

theorem short (x : Part k m) : ∀ i, k-1 ≤ i.val → get (drop x (base x)) i = 0 := by
  intro i hi
  have := i.isLt
  rw [dropped,base,dite_eq_left (show 0 < k by omega)]
  exact Nat.sub_eq_zero_of_le (mono x hi)

theorem canonical (I : Index k m) (x : Part k m) : drop x (base x) ∈ seeds I := by
  rw [seeds,I.items_eq,List.mem_filter]
  exact ⟨mem_parts _,decide_eq_true (below_succ.mpr (short x))⟩

theorem seeds_length (I : Index k m) : (seeds I).length = Hybrid.width k m :=
  prior_eq I (Nat.sub_le ..)

@[noinline] def build (I : Index k m) : Tensor × ℕ :=
  tab (seeds I) fun x => Exact.rows I x (k-1) (Nat.sub_le ..)

private theorem stored_filtered (xs : List (Part k m)) (f : Part k m → Table × ℕ)
    (acc : Tensor × ℕ) (x : Part k m) :
    let T := xs.foldl (fun a p =>
      let v := f p
      (a.1.insert (key p) v.1,a.2 + v.2)) acc
    T.1.getD (key x) ∅ = if x ∈ xs then (f x).1 else acc.1.getD (key x) ∅ := by
  induction xs generalizing acc with
  | nil => simp
  | cons y xs ih =>
    simp only [List.foldl_cons,ih,Std.HashMap.getD_insert,beq_iff_eq,key_injective.eq_iff,
      List.mem_cons]
    by_cases h : x = y
    · subst y; simp
    simp [h,Ne.symm h]

theorem access (I : Index k m) (x y z : Part k m) :
    Atlas.coeff (build I).1 (drop x (base x)) (drop y (base y)) z =
      binary (drop x (base x)) (drop y (base y)) z := by
  rw [Atlas.coeff,build,tab,stored_filtered,ite_eq_left (canonical I x),binary_comm]
  exact Exact.rows_eq I _ (k-1) (Nat.sub_le ..) _ (short y) z

def coeff (T : Tensor) (x y z : Part k m) :=
  if base x + base y ≤ base z then
    Atlas.coeff T (drop x (base x)) (drop y (base y)) (drop z (base x + base y))
  else 0

theorem coeff_eq (I : Index k m) (x y z : Part k m) :
    coeff (build I).1 x y z = binary x y z := by
  rw [normalize,coeff,access]

private theorem visit_interval (xs : List (Part k m)) (f : Part k m → Table × ℕ)
    (acc : Tensor × ℕ) {l b : ℕ} (lo : ∀ y, l ≤ 2*(f y).2) (hi : ∀ y, (f y).2 ≤ b) :
    let T := xs.foldl (fun u p =>
      let v := f p
      (u.1.insert (key p) v.1,u.2 + v.2)) acc
    2*acc.2 + xs.length*l ≤ 2*T.2 ∧ T.2 ≤ acc.2 + xs.length*b := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    obtain ⟨a,c⟩ := ih (acc.1.insert (key x) (f x).1,acc.2 + (f x).2)
    dsimp only at a c
    have := lo x
    have := hi x
    omega

theorem canonical_lower (I : Index k m) (x : Part k m) :
    (k+1) * Hybrid.width k m ^ 2 ≤ 2*(Exact.rows I x (k-1) (Nat.sub_le ..)).2 := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (Exact.rows_lower ..))
  match k with
  | 0 => simp [Hybrid.width,Exact.prior,below]
  | 1 => simp [Hybrid.width,Exact.prior,below]
  | k+2 =>
    rw [show k+2-1 = k+1 by omega,prior_eq I (by omega)]
    apply le_trans (Nat.mul_le_mul_left _ (paired k m).2)
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    exact le_of_eq (by ring)

theorem tensor_bounds (I : Index k m) :
    (k+1) * Hybrid.width k m ^ 3 ≤ 2*(build I).2 ∧
      (build I).2 ≤ (2*k+1) * Hybrid.width k m ^ 3 := by
  have h : 2*0+(seeds I).length*((k+1)*Hybrid.width k m ^ 2) ≤ 2*(build I).2 ∧
      (build I).2 ≤ 0+(seeds I).length*(Exact.multiplier k * Hybrid.width k m ^ 2) :=
    visit_interval (seeds I) (fun x => Exact.rows I x (k-1) (Nat.sub_le ..)) (∅,0)
      (canonical_lower I) (canonical_cost I)
  rw [seeds_length,Exact.multiplier] at h
  exact ⟨(le_of_eq (by ring)).trans h.1,h.2.trans_eq (by ring)⟩

theorem tensor (I : Index k m) :
    (∀ x y z : Part k m, coeff (build I).1 x y z = binary x y z) ∧
      (build I).2 ≤ (2*k+1) * Hybrid.width k m ^ 3 :=
  ⟨coeff_eq I,(tensor_bounds I).2⟩

@[noinline] def read (I : Thunk (Index k m)) (T : Thunk (Tensor × ℕ)) (x y : Part k m) :=
  match immediate x y with
  | some l => l
  | none =>
    let x' := drop x (base x)
    let y' := drop y (base y)
    let shift := base x + base y
    (bucket I.get.layers (size x + size y)).filter fun z =>
      0 < if shift ≤ base z then Atlas.coeff T.get.1 x' y' (drop z shift) else 0

/-- Single-query specification. Compiled sharing uses the prepared record. -/
@[noinline] def step (I : Thunk (Index k m)) : DP.Trans k m :=
  read I (Thunk.mk fun _ => build I.get)

theorem step_eq (I : Thunk (Index k m)) : step I = transition := by
  rw [← Atlas.step_eq I]
  funext x y
  rw [step,Atlas.step,read,Atlas.read]
  cases immediate x y with
  | some => rfl
  | none =>
    change (bucket I.get.layers (size x + size y)).filter
      (fun z => 0 < coeff (build I.get).1 x y z) =
      (bucket I.get.layers (size x + size y)).filter
      (fun z => 0 < Atlas.coeff (Atlas.build I.get).1 x y z)
    simp only [coeff_eq,(Atlas.tensor I.get).1]

@[noinline] def prep (I : Thunk (Index k m)) : Packed.Next k m :=
  ⟨read I (Thunk.mk fun _ => build I.get)⟩

def kernel : Packed.Kernel where
  step := prep
  degree := Score.Dyadic.degree
  step_eq := step_eq
  degree_eq := Score.Dyadic.degree_eq

end ThreePlane.Compute.LR.Product.Atlas.Det
