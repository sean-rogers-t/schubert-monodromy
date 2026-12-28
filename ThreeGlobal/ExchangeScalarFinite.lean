module

public import ThreeGlobal.ExchangeScalarCount
public import ThreeGlobal.ExchangeSeparate

/-!
# Count any finite constructible set over independent parameters

All trial graphs have one scalar and one copy of the tuple. The maximum
of the image cardinalities is the exact point count since some trial
is injective. The trial list length is bounded from the syntax.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open QF Separate Eliminate
variable {T σ E : Type} [Field E] [IsAlgClosed E] [CharZero E]
    [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]

def maximum (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: s => max (f i) (maximum f s)

theorem maximum_le {s : List ℕ} {n : ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, f i ≤ n) :
    maximum f s ≤ n := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    rw [maximum]
    exact max_le (h _ List.mem_cons_self) (ih fun j hj => h _ (List.mem_cons_of_mem _ hj))

theorem le_maximum (f : ℕ → ℕ) {s : List ℕ} {i : ℕ} (h : i ∈ s) : f i ≤ maximum f s := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    rw [maximum]
    rcases List.mem_cons.mp h with rfl|p
    · exact le_max_left _ _
    exact (ih p).trans (le_max_right ..)

def countUpTo (p : QF T σ) (upper : ℕ) : ℕ :=
  maximum (fun t => countValues (linear t) p) (trials σ upper)

def count (p : QF T σ) : ℕ := countUpTo p (box p)

theorem countUpTo_eq (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ)
    (fin : {w | Holds x w p}.Finite) (upper : ℕ)
    (le : Nat.card {w // Holds x w p} ≤ upper) :
    countUpTo p upper = Nat.card {w // Holds x w p} := by
  let S := {w | Holds x w p}
  change countUpTo p upper = Nat.card ↥S
  rw [countUpTo,Nat.card_coe_set_eq]
  apply le_antisymm
  · apply maximum_le
    intro i _
    rw [countValues_eq x hx _ _ fin]
    exact Set.ncard_image_le fin
  obtain ⟨t,ht,inj⟩ := Separate.exists_injective x S fin upper le
  have same : countValues (Separate.linear t) p = S.ncard :=
    (countValues_eq x hx _ p fin).trans inj.ncard_image
  rw [← same]
  exact le_maximum (fun i => countValues (Separate.linear i) p) ht

theorem count_eq (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ)
    (fin : {w | Holds x w p}.Finite) :
    count p = Nat.card {w // Holds x w p} :=
  countUpTo_eq x hx p fin _ (box_bound x p fin)

end ThreePlane.Compute.Scalar
