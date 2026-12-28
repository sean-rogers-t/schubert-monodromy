module

public import ThreeGlobal.ExchangeLREvents
public import ThreeGlobal.ExchangeLRBinomialRow

/-! Incremental evaluation of a signed binomial kernel at sorted queries. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

def atom (d x q : ℕ) : ℤ :=
  if q ≤ x then ((x-q+d).choose d : ℤ) else 0

def insert (d : ℕ) (m : Array ℤ) (e : Event) : Array ℤ :=
  let t := falling e.1 (d+1)
  Array.ofFn fun i : Fin (d+1) =>
    (m[i.val]?).getD 0 + e.2 * (t[i.val]?).getD 0

theorem insert_eq (d : ℕ) (m : Array ℤ) (e : Event) :
    insert d m e = Array.ofFn fun i : Fin (d+1) =>
      (m[i.val]?).getD 0 + e.2 * ((-1 : ℤ)^i.val * (e.1.choose i.val : ℤ)) := by
  rw [insert,falling_eq]
  dsimp only
  congr 1
  funext i
  conv => lhs; rhs; rhs; rw [Array.getElem?_eq_getElem (by simpa using i.isLt),Option.getD_some,Array.getElem_ofFn]

def query (d : ℕ) (m : Array ℤ) (x : ℕ) : ℤ :=
  let t := rising x (d+1)
  ∑ i ∈ Finset.range (d+1), (m[i]?).getD 0 * (t[d-i]?).getD 0

theorem query_eq (d : ℕ) (m : Array ℤ) (x : ℕ) :
    query d m x = ∑ i ∈ Finset.range (d+1),
      (m[i]?).getD 0 * ((x + (d-i)).choose (d-i) : ℤ) := by
  rw [query,rising_eq]
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  conv => lhs; rhs; rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega),
    Option.getD_some,Array.getElem_ofFn]

theorem query_empty (d x : ℕ) : query d #[] x = 0 := by
  simp [query]

theorem query_insert (d : ℕ) (m : Array ℤ) (e : Event) (x : ℕ) (h : e.1 ≤ x) :
    query d (insert d m e) x = query d m x + e.2 * atom d x e.1 := by
  rw [atom,ite_eq_left h,vandermonde x e.1 d h,query_eq,query_eq,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have lt : i < (insert d m e).size := by simpa [insert] using hi
  rw [Array.getElem?_eq_getElem lt,Option.getD_some]
  simp only [insert_eq,Array.getElem_ofFn,add_mul,mul_assoc]

/-- At each step either insert a shift or answer a query. A shift is
processed *before* all queries of equal key. Start with fuel |A|+|B|. -/
def sweep (d : ℕ) : ℕ → List Event → List Event → Array ℤ → ℤ → ℤ
  | 0, _, _, _, s => s
  | _+1, [], _, _, s => s
  | n+1, a::as, [], m, s => sweep d n as [] m (s + a.2 * query d m a.1)
  | n+1, a::as, b::bs, m, s =>
    if b.1 ≤ a.1 then sweep d n (a::as) bs (insert d m b) s
    else sweep d n as (b::bs) m (s + a.2 * query d m a.1)

private theorem past (d x : ℕ) (b : Event) (bs : List Event)
    (sb : (b::bs).Pairwise fun a b => a.1 ≤ b.1) (hlt : ¬ b.1 ≤ x) :
    weight (b::bs) (atom d x) = 0 := by
  have le := (List.pairwise_cons.mp sb).1
  have h (e : Event) (he : e ∈ b :: bs) : atom d x e.1 = 0 := by
    rw [atom,ite_eq_right]
    rcases List.mem_cons.mp he with rfl | mem
    · exact hlt
    exact fun he => hlt ((le e mem).trans he)
  rw [weight_congr (g := fun _ => 0) h]
  clear h sb le
  generalize b::bs = l
  induction l with
  | nil => rfl
  | cons e es ih => rw [weight_cons,ih,mul_zero,zero_add]

theorem sweep_eq (d n : ℕ) (A B : List Event) (m : Array ℤ) (s : ℤ)
    (fuel : A.length+B.length ≤ n) (sa : A.Pairwise fun a b => a.1 ≤ b.1)
    (sb : B.Pairwise fun a b => a.1 ≤ b.1) :
    sweep d n A B m s = s + weight A (fun x => query d m x + weight B (atom d x)) := by
  induction n generalizing A B m s with
  | zero =>
    have e : A = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e,sweep,weight_nil,add_zero]
  | succ n ih =>
    cases A with
    | nil => rw [sweep,weight_nil,add_zero]
    | cons a as =>
      rw [List.length_cons] at fuel
      obtain ⟨above,rest⟩ := List.pairwise_cons.mp sa
      cases B with
      | nil =>
        rw [sweep,ih _ _ _ _ (by omega) rest sb,weight_cons,weight_nil,add_zero,add_assoc]
      | cons b bs =>
        rw [List.length_cons] at fuel
        rw [sweep]
        split
        next h =>
          rw [ih _ _ _ _ (by simp only [List.length_cons];omega) sa
            (List.pairwise_cons.mp sb).2]
          congr 1
          apply weight_congr
          intro e he
          have le : b.1 ≤ e.1 := by
            rcases List.mem_cons.mp he with rfl|he
            · exact h
            exact h.trans (above _ he)
          rw [query_insert d m b _ le,weight_cons,add_assoc]
        next h =>
          rw [ih _ _ _ _ (by simp only [List.length_cons];omega) rest sb,
            weight_cons,past d _ b bs sb h,add_zero,add_assoc]

def evaluate (d : ℕ) (A B : List Event) : ℤ :=
  sweep d (A.length+B.length) (ordered A) (ordered B) #[] 0

theorem evaluate_eq (d : ℕ) (A B : List Event) :
    evaluate d A B = weight A (fun x => weight B (atom d x)) := by
  rw [evaluate,sweep_eq _ _ _ _ _ _
      (by rw [(ordered_perm A).length_eq,(ordered_perm B).length_eq]) (sorted A) (sorted B),
    zero_add,weight_perm (ordered_perm A)]
  apply weight_congr
  intro e _
  rw [query_empty,zero_add,weight_perm (ordered_perm B)]

end ThreePlane.Compute.LR.Signed.MITM
