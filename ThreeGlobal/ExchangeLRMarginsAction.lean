module

public import ThreeGlobal.ExchangeLRMargins
public import ThreeGlobal.ExchangeLRDispatch

/-! The reduction on raw partitions uses only positive-degree problems. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

def labels (xs : List ℕ) (a b : ℕ) := (a :: (xs ++ [b])).map fun i => [i]

theorem valid (xs : List ℕ) (a b : ℕ) (h : xs.sum = a+b) :
    ValidInput 2 xs.sum (labels xs a b) := by
  constructor
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    simp at hx
    have le : x ≤ xs.sum := by
      rcases hx with e|inl|e
      · omega
      · exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ inl
      · omega
    simp [le]
  · simp [labels,Function.comp_def,h]
    omega

/-- A balanced instance with arbitrary (including zero) margins has
a nonempty fiber. Its action in degree D > 1 has a single level (D,1). -/
theorem answer (xs : List ℕ) (a b : ℕ) (h : xs.sum = a+b) :
    let d := Nat.card (Tables a xs)
    0 < d ∧ algorithm 2 xs.sum (labels xs a b) =
      .positive d (if d = 1 then [] else [(d,1)]) := by
  obtain ⟨e,pos⟩ := reduction xs a b h
  refine ⟨pos, ?_⟩
  have eq : rowWeights (labels xs a b) = a :: (xs ++ [b]) := by
    simp [labels,rowWeights,Function.comp_def]
  rw [algorithm_eq,classify_rows_eq jump (valid xs a b h),eq,e,Pieri.single,ite_eq_right pos.ne']
  split <;> simp_all

end ThreePlane.Compute.LR.Margins
