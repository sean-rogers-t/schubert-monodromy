module

public import ThreeGlobal.ExchangeSimplifyEdges
public import ThreeGlobal.ExchangeSimplifyStretched

/-!
# Repeated dimension reduction before a general classifier

The partial classifier first tries interleaved dimension reductions and
rectangle recognition. If it declines, the original extension recognizer
is still available, with iterated dimension reduction as its fallback.
This retains the guarantees for all previously recognized towers.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Compute Algorithm.Extension

abbrev Solver := ℕ → ℕ → Partitions → Answer
abbrev Reduction := ℕ → ℕ → Partitions → Move

def Sound (r : Reduction) : Prop :=
  ∀ {k m l}, ValidInput k m l → Move.Spec k m l (r k m l)

def loop (r : Reduction) (base : Solver) : ℕ → Solver
  | 0, k, m, l => base k m l
  | fuel+1, k, m, l =>
    match r k m l with
    | .stop => base k m l
    | .empty => .zero
    | .next u v t => loop r base fuel u v t

def run (r : Reduction) (base : Solver) (fuel k m : ℕ) (l : Partitions) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => loop r base fuel k m l

variable {r : Reduction} {base : Solver} {k m : ℕ} {l : Partitions}

theorem loop_eq (s : Sound r) (good : ∀ k m l, base k m l = Compute.classify k m l)
    (fuel : ℕ) (v : ValidInput k m l) :
    loop r base fuel k m l = Compute.classify k m l := by
  induction fuel generalizing k m l with
  | zero => exact good ..
  | succ fuel ih =>
    have h := s v
    rw [loop]
    split
    next => exact good ..
    next e => rw [e] at h; exact Eq.symm h
    next u w t e =>
      rw [e] at h
      exact (ih h.2.1).trans h.2.2

theorem run_eq (s : Sound r) (good : ∀ k m l, base k m l = Compute.classify k m l)
    (fuel k m : ℕ) (l : Partitions) :
    run r base fuel k m l = Compute.classify k m l := by
  rw [run]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h => exact loop_eq s good fuel ((validate_iff_validInput ..).mp h)

/-- The general solver is needed only where the reduction stops. -/
theorem loop_terminal (s : Sound r)
    (terminal : ∀ k m l, ValidInput k m l → r k m l = .stop → base k m l = Compute.classify k m l)
    {fuel : ℕ} (enough : k+m < fuel) (v : ValidInput k m l) :
    loop r base fuel k m l = Compute.classify k m l := by
  induction fuel generalizing k m l with
  | zero => omega
  | succ fuel ih =>
    have h := s v
    rw [loop]
    split
    next e => exact terminal _ _ _ v e
    next e => rw [e] at h; exact Eq.symm h
    next u w t e =>
      rw [e] at h
      obtain ⟨size,ok,eq⟩ := h
      exact (ih (by omega) ok).trans eq

def accelerate (base : Solver) (fuel k m : ℕ) (l : Partitions) : Answer :=
  match probe fuel k m l with
  | some ans => ans
  | none => Algorithm.Extension.accelerate (run step base fuel) fuel k m l

theorem accelerate_congr (good : ∀ k m l, base k m l = Compute.classify k m l)
    (fuel k m : ℕ) (l : Partitions) :
    accelerate base fuel k m l = Compute.classify k m l := by
  rw [accelerate]
  split
  next hit => exact (probe_sound hit).symm
  have eq : run step base fuel = Compute.classify := by
    funext u v t
    exact run_eq (fun hv => step_spec hv) good fuel u v t
  rw [eq,Algorithm.Extension.accelerate_eq]

theorem accelerate_eq (fuel k m : ℕ) (l : Partitions) :
    accelerate Compute.classify fuel k m l = Compute.classify k m l :=
  accelerate_congr (fun _ _ _ => rfl) fuel k m l

theorem built_accelerates {xs : Levels} (b : Built k m l xs)
    (base : Solver) (fuel : ℕ) (enough : k < fuel) :
    accelerate base fuel k m l = .positive (Wreath.towerDegree xs) xs := by
  rw [accelerate]
  split
  next hit => exact (probe_sound hit).symm.trans ((Algorithm.Extension.fast_eq ..).symm.trans b.fast)
  exact b.accelerates _ fuel enough (List.Perm.refl _)

theorem Stretched.accelerates {xs : Levels} (b : Stretched k m l xs)
    (base : Solver) (fuel : ℕ) (enough : xs.length < fuel) :
    accelerate base fuel k m l = .positive (Wreath.towerDegree xs) xs := by
  rw [accelerate,b.computes fuel enough]

def fast (k m : ℕ) (l : Partitions) : Answer :=
  accelerate normalized (k+m+1) k m l

theorem fast_eq (k m : ℕ) (l : Partitions) : fast k m l = Compute.classify k m l :=
  accelerate_congr normalized_eq _ k m l

theorem Stretched.fast {xs : Levels} (b : Stretched k m l xs) :
    Simplify.fast k m l = .positive (Wreath.towerDegree xs) xs :=
  b.accelerates _ _ (by have := b.length_le; omega)

end ThreePlane.Exchange.Simplify
