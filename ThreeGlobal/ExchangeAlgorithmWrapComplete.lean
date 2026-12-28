module

public import ThreeGlobal.ExchangeAlgorithmWrap

/-!
# The extension recognizer succeeds in every rank

Arbitrary permutations of the labels are allowed at each level. For
these families the result is independent of the fallback solver.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open Wreath ThreePlane.Compute

variable {k m j w : ℕ} {l all : Partitions} {xs : Levels}

private theorem height (v : ValidInput k m l) (p : all.Perm (added k m j w l)) :
    (all.map List.length).max? = some (k+j) := by
  apply List.max?_eq_some_iff.mpr
  constructor
  · refine List.mem_map.mpr ⟨List.replicate (k+j) w,p.mem_iff.mpr ?_,List.length_replicate⟩
    simp [added]
  intro t h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  replace hu := p.mem_iff.mp hu
  simp only [added,List.mem_cons] at hu
  rcases hu with rfl|rfl|rfl|rfl|hu
  · rw [List.length_replicate]; omega
  · rw [List.length_replicate]; omega
  · rw [List.length_replicate]
  · rw [List.length_replicate]
  exact (v.1 u hu).1.trans (by omega)

private theorem breadth (v : ValidInput k m l) (p : all.Perm (added k m j w l)) (lo : 1 ≤ j) :
    all.flatten.max? = some (m+w) := by
  apply List.max?_eq_some_iff.mpr
  constructor
  · refine List.mem_flatten.mpr ⟨List.replicate j (m+w),p.mem_iff.mpr ?_,?_⟩
    · simp [added]
    exact List.mem_replicate.mpr ⟨by omega,rfl⟩
  intro t h
  obtain ⟨u,hu,ht⟩ := List.mem_flatten.mp h
  replace hu := p.mem_iff.mp hu
  simp only [added,List.mem_cons] at hu
  rcases hu with rfl|rfl|rfl|rfl|hu
  · exact (List.mem_replicate.mp ht).2.le
  · exact (List.mem_replicate.mp ht).2.le
  · rw [(List.mem_replicate.mp ht).2]; omega
  · rw [(List.mem_replicate.mp ht).2]; omega
  exact ((v.1 u hu).2.1 t ht).trans (by omega)

private theorem erased (p : all.Perm (added k m j w l)) :
    (remove k m j w all).Perm l := by
  let A := List.replicate j (m+w)
  let B := List.replicate (k+j) w
  have h : all.Perm (A :: A :: B :: B :: l) := p
  have e := (((h.erase A).erase A).erase B).erase B
  simp only [List.erase_cons_head] at e
  exact e

theorem peel_complete (v : ValidInput k m l) (p : all.Perm (added k m j w l))
    (lo : 1 ≤ j) (pos : 1 ≤ w) :
    ∃ rest, rest.Perm l ∧
      peel (k+(j+j)) (m+(w+w)) all = some ⟨k,m,rest,j,w⟩ := by
  have h := erased p
  refine ⟨_,h,?_⟩
  have eq : guess (k+(j+j)) (m+(w+w)) all =
      ⟨k,m,remove k m j w all,j,w⟩ := by
    simp only [guess,height v p,breadth v p lo,Option.getD_some]
    rw [show k+(j+j)-(k+j) = j by omega,show m+(w+w)-(m+w) = w by omega,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
  have test : Matches ⟨k,m,remove k m j w all,j,w⟩ (k+(j+j)) (m+(w+w)) all := by
    refine ⟨lo,pos,rfl,rfl,List.Perm.trans ?_ p.symm⟩
    exact (((h.cons _).cons _).cons _).cons _
  dsimp only [peel]
  rw [eq,ite_eq_left test]

/-- A sequence of four-rectangle extensions from any point rectangle.
Labels may be rearranged anywhere, including between successive steps. -/
inductive Built : ℕ → ℕ → Partitions → Levels → Prop
  | start {k m : ℕ} {l : Partitions} (v : ValidInput k m l) (h : k = 0 ∨ m = 0) :
      Built k m l []
  | extend {k m : ℕ} {l : Partitions} {xs : Levels} {j w : ℕ} (b : Built k m l xs) (lo : 1 ≤ j) (pos : 1 ≤ w) :
      Built (k+(j+j)) (m+(w+w)) (added k m j w l) (xs ++ [(j+w,min j w)])
  | perm {k m : ℕ} {l : Partitions} {xs : Levels} {all : Partitions} (b : Built k m l xs) (p : l.Perm all) :
      Built k m all xs

theorem Built.valid (b : Built k m l xs) : ValidInput k m l := by
  induction b with
  | start v _ => exact v
  | extend _ _ _ ih => exact valid_added ih _ _
  | perm _ p ih => exact valid_perm p ih

/-- No value returned by the fallback function affects these inputs.
The proof follows the execution of the recognizer, independently of
the (generally impractical) reference solver. -/
theorem Built.accelerates (b : Built k m l xs) (base : ℕ → ℕ → Partitions → Answer)
    (fuel : ℕ) (bound : k < fuel) (p : all.Perm l) :
    accelerate base fuel k m all = .positive (towerDegree xs) xs := by
  induction b generalizing fuel all with
  | start v h =>
    cases fuel with
    | zero => omega
    | succ f =>
      have test := (validate_iff_validInput ..).mpr (valid_perm p.symm v)
      rw [accelerate,ite_eq_left ⟨h,test⟩]
      rfl
  | perm _ q ih => exact ih fuel bound (p.trans q.symm)
  | @extend k m l xs j w b lo pos ih =>
    obtain ⟨rest,perm,peeled⟩ := peel_complete b.valid p lo pos
    cases fuel with
    | zero => omega
    | succ f =>
      have notZero : ¬ ((k+(j+j) = 0 ∨ m+(w+w) = 0) ∧
          validate (k+(j+j)) (m+(w+w)) all = none) := by omega
      rw [accelerate,ite_eq_right notZero,peeled]
      simp only [ih f (by omega) perm,towerDegree,List.map_append,List.map_cons,
        List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one]

theorem Built.fast (b : Built k m l xs) :
    Extension.fast k m l = .positive (towerDegree xs) xs :=
  b.accelerates _ _ (Nat.lt_succ_self k) (List.Perm.refl _)

/-- Given the inner-first list, construct an input recognized by the
accelerator. This is a producer of examples, not an input to the solver. -/
def grow (problem : ℕ × ℕ × Partitions) (a : ℕ × ℕ) : ℕ × ℕ × Partitions :=
  let (k,m,l) := problem
  let (N,j) := a
  let w := N-j
  (k+(j+j),m+(w+w),added k m j w l)

def encode (xs : Levels) : ℕ × ℕ × Partitions := xs.foldl grow (0,0,[])

theorem encode_built (xs : Levels) (valid : ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) :
    Built (encode xs).1 (encode xs).2.1 (encode xs).2.2 xs := by
  induction xs using List.reverseRecOn with
  | nil => exact Built.start (by simp [ValidInput,encode]) (.inl rfl)
  | append_singleton ys a ih =>
    obtain ⟨N,j⟩ := a
    have h := ih (fun z hz => valid z (List.mem_append_left _ hz))
    have ⟨lo,hi⟩ : 1 ≤ j ∧ 2*j ≤ N := valid (N,j) (by simp)
    have b := h.extend (w := N-j) lo (by omega)
    rw [min_eq_left (by omega : j ≤ N-j),Nat.add_sub_of_le (by omega : j ≤ N)] at b
    rw [encode,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact b

theorem encode_fast (xs : Levels) (valid : ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) :
    fast (encode xs).1 (encode xs).2.1 (encode xs).2.2 = .positive (towerDegree xs) xs :=
  (encode_built xs valid).fast

end ThreePlane.Exchange.Algorithm.Extension
