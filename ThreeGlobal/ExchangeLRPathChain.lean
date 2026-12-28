module

public import ThreeGlobal.ExchangeLRPath

/-!
# Littlewood–Richardson fillings of two-row skew diagrams

Record each row by its runs of ones and twos, read left to right.
These are all entries because the content has at most two parts.
The ballot test in the right-to-left, top-row-first reading order
forces no twos in the first row and permits at most as many twos in
the second row as ones in the first. Strict columns say that every
bottom one precedes the added top boxes, and the lower row ends no
later than the last top one.

A chain records one such skew filling for each factor and ends at a
specified rectangle. We use the original contents, including their
height-two columns. The bijection with paths proves column removal and
the dynamic program directly for this combinatorial definition.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

/-- Run lengths of an LR skew filling added to shape `(x,y)`. -/
@[ext] structure Filling (x y : ℕ) (p : ℕ × ℕ) where
  topOnes : ℕ
  topTwos : ℕ
  botOnes : ℕ
  botTwos : ℕ
  ones : topOnes + botOnes = p.1
  twos : topTwos + botTwos = p.2
  ballotTop : topTwos = 0
  ballotBot : topTwos + botTwos ≤ topOnes
  columnsLeft : y + botOnes ≤ x
  columnsRight : y + botOnes + botTwos ≤ x + topOnes

namespace Filling

variable {x y : ℕ} {p : ℕ × ℕ}

def upper (f : Filling x y p) : ℕ := x + f.topOnes + f.topTwos

def lower (f : Filling x y p) : ℕ := y + f.botOnes + f.botTwos

theorem order (f : Filling x y p) : f.lower ≤ f.upper :=
  f.columnsRight.trans (Nat.le_add_right _ _)

theorem area (f : Filling x y p) : f.upper + f.lower = x + y + (p.1 + p.2) := by
  have := f.ones
  have := f.twos
  unfold upper lower
  omega

theorem gap (f : Filling x y p) :
    f.upper - f.lower = x - y + (p.1 - p.2) - 2*f.botOnes := by
  have := f.ones
  have := f.twos
  have := f.ballotBot
  have := f.ballotTop
  have := f.columnsLeft
  unfold upper lower
  omega

/-- The lower row's run of ones is the unique free parameter. -/
def choices (h : y ≤ x) (hp : p.2 ≤ p.1) :
    Fin (min (x - y) (p.1 - p.2) + 1) ≃ Filling x y p where
  toFun i :=
    { topOnes := p.1 - i.val
      topTwos := 0
      botOnes := i.val
      botTwos := p.2
      ones := by omega
      twos := by omega
      ballotTop := rfl
      ballotBot := by omega
      columnsLeft := by omega
      columnsRight := by omega }
  invFun f := ⟨f.botOnes, by
    have := f.columnsLeft
    have := f.ones
    have := f.twos
    have := f.ballotBot
    omega⟩
  left_inv i := rfl
  right_inv f := by
    have := f.ones
    have := f.twos
    have := f.ballotTop
    apply Filling.ext <;> dsimp <;> omega

end Filling

/-- Chains from shape `(x,y)` to the rectangle `(m,m)` with the ordered
contents `t`. Every intermediate shape grows by inclusion. -/
def Chain (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Type
  | x, y, [] => if x = m ∧ y = m then Unit else Empty
  | x, y, p :: t => Σ f : Filling x y p, Chain m f.upper f.lower t

/-- Remove all doubled columns from each content. -/
def weights (t : List (ℕ × ℕ)) := t.map fun p => p.1 - p.2

def area (t : List (ℕ × ℕ)) := (t.map fun p => p.1 + p.2).sum

def pathEquivChain {m x y : ℕ} {t : List (ℕ × ℕ)} (h : y ≤ x)
    (ord : ∀ p ∈ t, p.2 ≤ p.1) (ar : x + y + area t = 2*m) :
    Path (x-y) (weights t) ≃ Chain m x y t := by
  induction t generalizing x y with
  | nil =>
    simp only [area, List.map_nil, List.sum_nil] at ar
    have e : x-y = 0 ↔ x = m ∧ y = m := by omega
    simp only [weights, List.map_nil, Path, Chain, e]
    exact Equiv.refl _
  | cons p t ih =>
    rw [List.forall_mem_cons] at ord
    have s : x + y + (p.1 + p.2 + area t) = 2*m := ar
    rw [show weights (p :: t) = (p.1 - p.2) :: weights t from rfl, Path, Chain]
    refine Equiv.sigmaCongr (Filling.choices h ord.1) ?_
    intro i
    let f := Filling.choices h ord.1 i
    have a : f.upper + f.lower + area t = 2*m := by rw [f.area]; omega
    have g : f.upper - f.lower = x - y + (p.1 - p.2) - 2*i.val := f.gap
    rw [← g]
    exact ih f.order ord.2 a

theorem count_eq_card_chain {m : ℕ} {t : List (ℕ × ℕ)}
    (ord : ∀ p ∈ t, p.2 ≤ p.1) (ar : area t = 2*m) :
    count (weights t) = Nat.card (Chain m 0 0 t) := by
  rw [count_eq_card]
  exact Nat.card_congr (pathEquivChain (m := m) (x := 0) le_rfl ord (by omega))

theorem finite_chain {m : ℕ} {t : List (ℕ × ℕ)}
    (ord : ∀ p ∈ t, p.2 ≤ p.1) (ar : area t = 2*m) :
    Finite (Chain m 0 0 t) :=
  Finite.of_equiv _ (pathEquivChain (m := m) (x := 0) le_rfl ord (by omega))

end ThreePlane.Compute.LR
