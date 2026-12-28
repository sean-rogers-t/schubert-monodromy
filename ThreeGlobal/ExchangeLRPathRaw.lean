module

public import ThreeGlobal.ExchangeLRPathInduction
public import ThreeGlobal.ExchangeLRPathChain
public import ThreeGlobal.ExchangeLRPathScan

/-!
# LR chains, raw row differences, and column heights

Rows are padded only after validation. For the dual problem the difference
of the transposed row lengths is just the number of entries equal to one.
The two executable procedures have no geometric arguments.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Pieri

variable {ι : Type} [Fintype ι] {n m k t : ℕ} {p : ι → Fin 2 → ℕ}
    {l : List (List ℕ)}

def contents (p : ι → Fin 2 → ℕ) (e : Fin t ≃ ι) : List (ℕ × ℕ) :=
  List.ofFn fun i => (p (e i) 0, p (e i) 1)

theorem contents_shape (s : Shape p n m) (e : Fin t ≃ ι) :
    (∀ z ∈ contents p e, z.2 ≤ z.1) ∧ area (contents p e) = 2*m := by
  constructor
  · rw [contents, List.forall_mem_ofFn_iff]
    exact fun i => s.rows (e i) (by decide : (0 : Fin 2) ≤ 1)
  rw [area, contents, List.map_ofFn, Fin.sum_ofFn, ← s.area]
  exact Fintype.sum_equiv e _ _ fun i => by rw [Fin.sum_univ_two]; rfl

theorem count_contents (s : Shape p n m) (e : Fin t ≃ ι) :
    count (List.ofFn fun i => weight p (e i)) = Nat.card (Chain m 0 0 (contents p e)) := by
  obtain ⟨ord,ar⟩ := contents_shape s e
  rw [← count_eq_card_chain ord ar, weights, contents, List.map_ofFn]
  rfl

theorem degree_eq_card_chain (jump : Jump) (K : Type) [Field K] [CharZero K]
    (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = Nat.card (Chain m 0 0 (contents p e)) :=
  (degree_eq_count_of_charZero jump K s e).trans (count_contents s e)

/-- The geometric step is also necessary for the unrestricted count. -/
theorem jump_iff :
    Jump ↔ ∀ {I : Type} [Fintype I] {n m : ℕ} {q : I → Fin 2 → ℕ},
      Shape q n m → genericDegree ℚ n m q = count (values (weight q)) := by
  constructor
  · intro h I f n m q s
    let e := (Fintype.equivFin I).symm
    exact (degree_eq_count h s e).trans (count_perm (values_ofFn _ e)).symm
  intro all I f m a b d s u v
  rw [all s, all u, all v, count_branches]

def rowWeights (l : List (List ℕ)) : List ℕ :=
  l.map fun u => u[0]?.getD 0 - u[1]?.getD 0

def colWeights (l : List (List ℕ)) : List ℕ := l.map fun u => u.count 1

theorem rowWeights_eq (l : List (List ℕ)) :
    rowWeights l = List.ofFn (weight (rows 2 l)) := by
  rw [rowWeights, ← List.ofFn_getElem_eq_map]
  rfl

private theorem count_one (u : List ℕ) :
    u.count 1 = (u.map fun x => if x = 1 then 1 else 0).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.count_cons, List.map_cons, List.sum_cons, ih, add_comm]
    simp

private theorem colWeight_eq (i : Fin l.length) (h : (l.get i).length ≤ k) :
    (l.get i).count 1 = weight (fun i => twoColumns (rows k l i)) i := by
  have e : (List.ofFn (rows k l i)).count 1 = (l.get i).count 1 := by
    simp [rows_ofFn i h, List.count_replicate]
  rw [← e, count_one, List.map_ofFn, Fin.sum_ofFn, weight, twoColumns, twoColumns,
    Finset.card_filter, Finset.card_filter]
  symm
  apply Nat.sub_eq_of_eq_add
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if 0 < rows k l i j then 1 else 0) =
    (if rows k l i j = 1 then 1 else 0) + (if 1 < rows k l i j then 1 else 0)
  split_ifs <;> omega

theorem colWeights_eq (v : ValidInput k 2 l) :
    colWeights l = List.ofFn (weight (fun i => twoColumns (rows k l i))) := by
  rw [colWeights, ← List.ofFn_getElem_eq_map]
  exact congrArg List.ofFn (funext fun i => colWeight_eq i (v.1 _ (l.get_mem i)).1)

theorem classify_rows_eq (jump : Jump) (v : ValidInput 2 m l) :
    classify 2 m l = single (count (rowWeights l)) := by
  rw [classify_low ℚ v (.inl (by omega)), rowWeights_eq]
  exact congrArg single (degree_eq_count jump ((validInput_iff ..).mp v).2 (Equiv.refl _))

theorem classify_cols_eq (jump : Jump) (v : ValidInput k 2 l) :
    classify k 2 l = single (count (colWeights l)) := by
  have s := ((validInput_iff ..).mp v).2
  rw [classify_low ℚ v (.inl (by omega)), genericDegree,
    dual_degree ℚ s.size s.rows s.bound, colWeights_eq v]
  exact congrArg single (degree_eq_count jump (transpose_shape s) (Equiv.refl _))

def solveRows (m : ℕ) (l : List (List ℕ)) : Answer :=
  match validate 2 m l with
  | some e => .invalid e
  | none => single (fastCount (rowWeights l))

def solveCols (k : ℕ) (l : List (List ℕ)) : Answer :=
  match validate k 2 l with
  | some e => .invalid e
  | none => single (fastCount (colWeights l))

theorem solveRows_eq (jump : Jump) (m : ℕ) (l : List (List ℕ)) :
    solveRows m l = classify 2 m l := by
  rw [solveRows]
  split
  next h => exact ((classify_invalid ..).mpr h).symm
  next h => rw [fastCount_eq]; exact (classify_rows_eq jump ((validate_iff_validInput ..).mp h)).symm

theorem solveCols_eq (jump : Jump) (k : ℕ) (l : List (List ℕ)) :
    solveCols k l = classify k 2 l := by
  rw [solveCols]
  split
  next h => exact ((classify_invalid ..).mpr h).symm
  next h => rw [fastCount_eq]; exact (classify_cols_eq jump ((validate_iff_validInput ..).mp h)).symm

end ThreePlane.Compute.LR
