module

public import ThreeGlobal.ExchangeLRFast
public import ThreeGlobal.ExchangeLRDPBoundBase

/-!
# Inhabitation from binary supports

Hold out one label and look for its complement in the remaining
product. Every intermediate state is a partition. Equal outputs from
different predecessors overwrite the same key. The last extension
stops at the first witness, and all binary transitions share a lazy
rectangle index. No multiplicities are propagated between steps.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Orbit

open ThreePlane.Frame ThreePlane.Duality Product

variable {k m : ℕ} {A B : Type} [DecidableEq B] [Hashable B]

/-- Retain one witness per key without constructing the full list of outputs. -/
def gather (code : A → B) (xs : List A) (g : A → List A) : Std.HashMap B A :=
  xs.foldr (fun x t => (g x).foldr (fun y u => u.insert (code y) y) t) ∅

private theorem gather_eq (code : A → B) (xs : List A) (g : A → List A) :
    gather code xs g = DP.table code (fun _ => 0) (xs.flatMap g) := by
  have same (x : A) (y : Option A) : DP.better (fun _ => 0) x y = x := by
    cases y <;> simp [DP.better]
  rw [gather,DP.table]
  simp_rw [same]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.foldr_append,List.foldr_cons,ih]

/-- Stream one predecessor's outputs at a time into a common hash table. -/
def expand (I : Thunk (Index k m)) (y : Part k m) (xs : List (Part k m)) :
    List (Part k m) :=
  let a := Fast.part y
  let T := gather key xs (fun x => Fast.step I x a)
  T.toList.map Prod.snd

theorem expand_eq (I : Thunk (Index k m)) (y : Part k m) (xs : List (Part k m)) :
    expand I y xs = DP.compact key (fun _ => 0) (xs.flatMap fun x => transition x y) := by
  simp only [expand,Fast.part_eq,Fast.step_eq,gather_eq,DP.compact]

theorem mem_expand (I : Thunk (Index k m)) (y : Part k m) (xs : List (Part k m))
    (z : Part k m) :
    z ∈ expand I y xs ↔ ∃ x ∈ xs, z ∈ transition x y := by
  rw [expand_eq,← List.mem_flatMap]
  constructor
  · exact DP.kept
  intro h
  obtain ⟨w,hw,e,_⟩ := DP.improve key (fun _ => 0) h
  exact (key_injective e) ▸ hw

/-- Reachable shapes only, with no transition needed at a singleton. -/
def support (I : Thunk (Index k m)) : List (Part k m) → List (Part k m)
  | [] => [emptyPart k m]
  | [x] => [Fast.part x]
  | y :: x :: xs => expand I y (support I (x :: xs))

private theorem positive_indicator {P : Prop} [Decidable P] :
    0 < (if P then 1 else 0 : ℕ) ↔ P := by
  split <;> simp_all

theorem mem_support (I : Thunk (Index k m)) (l : List (Part k m)) (z : Part k m) :
    z ∈ support I l ↔ 0 < product l z := by
  induction l generalizing z with
  | nil => rw [support,List.mem_singleton,product_nil,empty_iff,positive_indicator]
  | cons y ys ih =>
    cases ys with
    | nil =>
      rw [support,List.mem_singleton,Fast.part_eq,product_single (Slice.factor k m),
        positive_indicator,eq_comm]
    | cons x xs =>
      rw [support,mem_expand,extend_support]
      simp_rw [ih]

theorem support_nodup (I : Thunk (Index k m)) (l : List (Part k m)) :
    (support I l).Nodup := by
  match l with
  | [] => simp [support]
  | [x] => simp [support]
  | y :: x :: xs =>
    rw [support,expand_eq]
    exact List.Nodup.of_map key (DP.compact_nodup _ _ _)

/-- All retained states fit in a single area bucket. -/
theorem support_length_le (I : Thunk (Index k m)) (l : List (Part k m)) :
    (support I l).length ≤ (bucket I.get.layers (l.map size).sum).length := by
  apply (support_nodup I l).length_le_of_subset
  intro z hz
  rw [mem_bucket]
  by_contra ne
  exact (Nat.ne_of_gt ((mem_support I l z).mp hz)) (product_vanish (Ne.symm ne))

/-- Query the last step directly, without materializing its union. -/
def reaches (I : Thunk (Index k m)) (z : Part k m) : List (Part k m) → Bool
  | [] => key z == key (emptyPart k m)
  | [x] => key z == key x
  | y :: x :: xs =>
    let a := Fast.part y
    let target := key z
    (support I (x :: xs)).any fun u => (Fast.step I u a).any fun t => key t == target

theorem reaches_iff (I : Thunk (Index k m)) (z : Part k m) (l : List (Part k m)) :
    reaches I z l = true ↔ z ∈ support I l := by
  match l with
  | [] => simp [reaches,support,key_injective.eq_iff]
  | [x] => simp [reaches,support,Fast.part_eq,key_injective.eq_iff]
  | y :: x :: xs =>
    rw [reaches,support,mem_expand]
    simp [Fast.step_eq,Fast.part_eq,List.any_eq_true,key_injective.eq_iff]

def hasPoint (l : List (Part k m)) : Bool :=
  let I := Thunk.mk fun _ => index k m
  match arrange l with
  | [] => reaches I (rectangle k m) []
  | x :: xs => reaches I (dual x) xs

theorem hasPoint_iff (l : List (Part k m)) : hasPoint l = true ↔ 0 < top l := by
  rw [hasPoint,← top_perm (arrange_perm l)]
  dsimp only
  split
  next h =>
    rw [h,reaches_iff,mem_support,← rectangle_coefficient (Slice.factor k m),
      coefficient_eq (Slice.factor k m)]
  next x xs h => rw [h,reaches_iff,mem_support,product,dual_dual]

variable {ι : Type} [Fintype ι] {n d : ℕ} {p : ι → Fin k → ℕ}

/-- Decide whether a balanced problem has any solutions on generic flags. -/
def inhabited (s : Shape p n m) (e : Fin d ≃ ι) : Bool :=
  hasPoint (ofShape s e)

theorem inhabited_iff (s : Shape p n m) (e : Fin d ≃ ι) :
    inhabited s e = true ↔ 0 < genericDegree ℚ n m p := by
  rw [inhabited,hasPoint_iff,generic_degree ℚ s e,degree_correct]

end ThreePlane.Compute.LR.Orbit
