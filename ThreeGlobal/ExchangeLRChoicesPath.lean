module

public import ThreeGlobal.ExchangeLRJointFast

/-!
# Reverse traversal of one arm

A rule bounds one coordinate and its rise to the next coordinate.
Before enumerating, propagate lower and upper bounds from the foot
of the arm towards the center. A reverse traversal then reads each
known target and branches only on the resulting interval of sources.
There is no product over different arms.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Choices

open ThreePlane.Exchange.Algorithm.Joint.Fast

structure Rule where
  lo : ℤ
  hi : ℤ
  rise : ℤ
  deriving Repr

def Rule.bounds (b : Rule) (y : ℤ) : Band := band b.lo b.hi b.rise y

def Rule.Allows (b : Rule) (x y : ℤ) : Prop :=
  0 ≤ y ∧ (b.bounds y).1 ≤ x ∧ x ≤ (b.bounds y).2

theorem Rule.allows_iff (b : Rule) (x y : ℤ) :
    b.Allows x y ↔ 0 ≤ y ∧ b.lo ≤ x ∧ x ≤ b.hi ∧ x ≤ y ∧ y ≤ x + b.rise := by
  simp only [Allows,bounds,band]
  split <;> dsimp only <;> omega

/-- Rules and assignments are stored in order from the center out. -/
inductive Legal : List Rule → List ℤ → ℤ → Prop where
  | nil (z : ℤ) : Legal [] [] z
  | cons {b : Rule} {bs : List Rule} {x z : ℤ} {xs : List ℤ} :
    b.Allows x z → Legal bs xs x → Legal (b :: bs) (x :: xs) z

def tighten (b : Rule) (tail : List Rule) : Rule :=
  match tail with
  | [] => b
  | c :: _ => ⟨max b.lo c.lo, min b.hi (c.hi + c.rise), b.rise⟩

def forward : List Rule → List Rule
  | [] => []
  | b :: bs =>
    let rest := forward bs
    tighten b rest :: rest

theorem tighten_ok {b : Rule} {x z : ℤ} {bs : List Rule} {xs : List ℤ}
    (h : b.Allows x z) (g : Legal bs xs x) : (tighten b bs).Allows x z := by
  cases g with
  | nil => exact h
  | cons step _ =>
    rw [Rule.allows_iff] at h step ⊢
    simp only [tighten]
    omega

theorem Legal.forward {bs : List Rule} {xs : List ℤ} {z : ℤ} (h : Legal bs xs z) :
    Legal (Choices.forward bs) xs z := by
  induction h with
  | nil => exact .nil _
  | cons hz _ ih => exact .cons (tighten_ok hz ih) ih

def interval (b : Band) : List ℤ :=
  (List.range (b.2 - b.1 + 1).toNat).map fun j : ℕ => b.1 + j

theorem mem_interval (b : Band) (x : ℤ) :
    x ∈ interval b ↔ b.1 ≤ x ∧ x ≤ b.2 := by
  rw [interval,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [List.mem_range] at h
    omega
  intro h
  exact ⟨(x-b.1).toNat,List.mem_range.mpr (by omega),by omega⟩

/-- The accumulator yields each completed assignment in increasing
vertex order. -/
def paths : List Rule → ℤ → List ℤ → List (List ℤ)
  | [], _, acc => [acc]
  | b :: bs, z, acc =>
    (interval (b.bounds z)).flatMap fun x => paths bs x (x :: acc)

theorem Legal.mem_paths {bs : List Rule} {xs : List ℤ} {z : ℤ} (h : Legal bs xs z)
    (acc : List ℤ) : xs.reverse ++ acc ∈ paths bs z acc := by
  induction h generalizing acc with
  | nil => exact List.mem_singleton_self _
  | @cons b bs x z xs hit _ ih =>
    rw [paths,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact List.mem_flatMap.mpr ⟨x,(mem_interval _ _).mpr hit.2,ih _⟩

end ThreePlane.Compute.LR.Choices
