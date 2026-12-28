module

public import ThreeGlobal.ExchangeLRSignedBase
import Mathlib.Data.List.Sort

/-!
# Equal weights and their multiplicities

Sort once, then compress each consecutive run in one pass. Expanding
these blocks gives a permutation of the input, and every distinct weight
contributes exactly one factor to the number of choices.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

def pushWeight (a : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a,1)]
  | (b,n) :: t =>
    if a = b then (a,n+1) :: t else (a,1) :: (b,n) :: t

def blocks (l : List ℕ) : List (ℕ × ℕ) :=
  (l.mergeSort (fun a b => a ≤ b)).foldr pushWeight []

def expand (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => List.replicate p.2 p.1

private theorem expand_fold (l : List ℕ) :
    expand (l.foldr pushWeight []) = l := by
  have step (a : ℕ) (ps : List (ℕ × ℕ)) :
      expand (pushWeight a ps) = a :: expand ps := by
    match ps with
    | [] => rfl
    | (b,n) :: t =>
      by_cases e : a = b
      · subst b
        simp [pushWeight, expand, List.replicate_succ]
      simp [pushWeight, e, expand]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, step, ih]

theorem blocks_perm (l : List ℕ) : (expand (blocks l)).Perm l := by
  rw [blocks, expand_fold]
  exact List.mergeSort_perm _ _

private theorem positive_fold (l : List ℕ) :
    ∀ p ∈ l.foldr pushWeight [], 0 < p.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    generalize l.foldr pushWeight [] = ps at *
    match ps with
    | [] => simp [pushWeight]
    | (b,n) :: t =>
      rw [List.forall_mem_cons] at ih
      rw [pushWeight]
      split
      · rw [List.forall_mem_cons]
        exact ⟨Nat.succ_pos _, ih.2⟩
      rw [List.forall_mem_cons]
      exact ⟨Nat.succ_pos _, List.forall_mem_cons.mpr ih⟩

private theorem ordered_fold (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    ((l.foldr pushWeight []).map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    have ord := ih rest
    have pos := positive_fold l
    have e := expand_fold l
    rw [List.foldr_cons]
    generalize l.foldr pushWeight [] = ps at *
    match ps with
    | [] => simp [pushWeight]
    | (b,n) :: t =>
      by_cases eq : a = b
      · subst b
        simpa [pushWeight] using ord
      have ne : n ≠ 0 := (pos (b,n) List.mem_cons_self).ne'
      have lt : a < b := lt_of_le_of_ne (first b (by rw [← e]; simp [expand, ne])) eq
      rw [List.map_cons, List.pairwise_cons] at ord
      simp only [pushWeight, ite_eq_right eq, List.map_cons, List.pairwise_cons,
        List.forall_mem_cons]
      exact ⟨⟨lt, fun c hc => lt.trans (ord.1 c hc)⟩, ord⟩

theorem blocks_nodup (l : List ℕ) : ((blocks l).map Prod.fst).Nodup :=
  (ordered_fold _ (List.pairwise_mergeSort' (· ≤ ·) l)).imp fun h => ne_of_lt h

private theorem expand_mem {ps : List (ℕ × ℕ)} {a : ℕ} (h : a ∈ expand ps) :
    a ∈ ps.map Prod.fst := by
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp h
  exact List.mem_map.mpr ⟨p,hp,(List.mem_replicate.mp e).2.symm⟩

theorem mem_blocks {a : ℕ} {l : List ℕ} :
    a ∈ (blocks l).map Prod.fst ↔ a ∈ l := by
  rw [← (blocks_perm l).mem_iff]
  refine ⟨fun h => ?_,expand_mem⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨p,hp,
    List.mem_replicate.mpr ⟨(positive_fold _ p hp).ne',rfl⟩⟩

theorem block_count {p : ℕ × ℕ} {l : List ℕ} (hp : p ∈ blocks l) :
    l.count p.1 = p.2 := by
  have q := List.perm_cons_erase hp
  have uniq := (q.map Prod.fst).nodup (blocks_nodup l)
  rw [List.map_cons, List.nodup_cons] at uniq
  have absent : p.1 ∉ expand ((blocks l).erase p) := fun h => uniq.1 (expand_mem h)
  have order : l.Perm (List.replicate p.2 p.1 ++ expand ((blocks l).erase p)) :=
    (blocks_perm l).symm.trans
      (List.Perm.flatMap_right (fun u : ℕ × ℕ => List.replicate u.2 u.1) q)
  rw [order.count_eq, List.count_append, List.count_replicate_self,
    List.count_eq_zero_of_not_mem absent, Nat.add_zero]

/-- Number of choices of one index per block. The empty product costs one call. -/
def work (l : List ℕ) : ℕ := ((blocks l).map fun p => p.2+1).prod

theorem work_eq (l : List ℕ) : work l = ∏ a ∈ l.toFinset, (l.count a + 1) := by
  have support : l.toFinset = ((blocks l).map Prod.fst).toFinset := by
    ext
    simp only [List.mem_toFinset, mem_blocks]
  rw [support, List.prod_toFinset _ (blocks_nodup l), List.map_map, work]
  exact congrArg List.prod (List.map_congr_left fun p hp => by simp [block_count hp])

theorem work_le_pow (l : List ℕ) : work l ≤ 2^l.length := by
  have bound (ps : List (ℕ × ℕ)) :
      (ps.map fun p => p.2+1).prod ≤ 2^(expand ps).length := by
    induction ps with
    | nil => simp [expand]
    | cons p t ih =>
      rw [List.map_cons, List.prod_cons, expand, List.flatMap_cons,
        List.length_append, List.length_replicate, pow_add]
      exact Nat.mul_le_mul p.2.lt_two_pow_self ih
  exact (bound (blocks l)).trans_eq (congrArg (2^·) (blocks_perm l).length_eq)

end ThreePlane.Compute.LR.Signed
