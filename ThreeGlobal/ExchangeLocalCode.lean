module

public import Mathlib.Data.List.Basic

/-! A nonzero entry starts a level. Its value is the maximal clique
size. Subsequent zeros continue that level. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

def code : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (n,j)::xs => (n-j+1) :: (List.replicate (j-1) 0 ++ code xs)

/-- Read the number of additional distances at each level from
right to left. A positive entry completes one Johnson level. -/
def read : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0,[])
  | v::l =>
    let z := read l
    if v = 0 then (z.1+1,z.2) else (0,(v+z.1,z.1+1)::z.2)

theorem read_zeros (r : ℕ) (tail : List ℕ) :
    read (List.replicate r 0 ++ tail) = ((read tail).1 + r,(read tail).2) := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ,read,ih,Nat.add_assoc]

theorem read_code {xs : List (ℕ × ℕ)} (h : ∀ x ∈ xs, 1 ≤ x.2 ∧ x.2 ≤ x.1) :
    read (code xs) = (0,xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨n,j⟩
    obtain ⟨⟨lo,hi⟩,ok⟩ := List.forall_mem_cons.mp h
    change 1 ≤ j at lo
    change j ≤ n at hi
    rw [code,read,read_zeros,ih ok]
    simp only [Nat.add_one_ne_zero,ite_false,Nat.zero_add]
    rw [show n-j+1+(j-1) = n by omega,show j-1+1 = j by omega]

variable {V W : Type}

def Closed (d : V → V → ℕ) (b : ℕ) : Prop :=
  ∀ x y z, d x y < b → d y z < b → d x z < b

def Clique (d : V → V → ℕ) (b t : ℕ) : Prop :=
  ∃ f : Fin t → V, ∀ i j, i ≠ j → d (f i) (f j) = b

def Marks (d : V → V → ℕ) (b v : ℕ) : Prop :=
  if v = 0 then ¬ Closed d b else Closed d b ∧ ∀ t, Clique d b t ↔ t ≤ v

/-- Project any older, finer levels away. The two tests descend
as soon as the strict lower segment and its boundary do. -/
theorem project {d : V → V → ℕ} {z : W → W → ℕ} {b r v : ℕ}
    {f : V → W} (onto : Function.Surjective f)
    (lt : ∀ x y, d x y < b ↔ z (f x) (f y) < r)
    (eq : ∀ x y, d x y = b ↔ z (f x) (f y) = r)
    (h : Marks z r v) : Marks d b v := by
  obtain ⟨g,right⟩ := onto.hasRightInverse
  have lift (x y) : d (g x) (g y) < b ↔ z x y < r := by rw [lt,right,right]
  unfold Marks at h ⊢
  split at h <;> rename_i hv
  · rw [ite_eq_left hv]
    intro c
    exact h (fun x y t h₁ h₂ => (lift x t).mp (c _ _ _ ((lift x y).mpr h₁)
      ((lift y t).mpr h₂)))
  rw [ite_eq_right hv]
  refine ⟨fun x y t h₁ h₂ => (lt x t).mpr (h.1 _ _ _ ((lt x y).mp h₁)
    ((lt y t).mp h₂)), fun t => ?_⟩
  rw [← h.2 t]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨f ∘ p,fun i j ne => (eq _ _).mp (hp i j ne)⟩
  rintro ⟨p,hp⟩
  exact ⟨fun i => g (p i),fun i j ne => by rw [eq,right,right,hp i j ne]⟩

end ThreePlane.Exchange.Wreath.Local
