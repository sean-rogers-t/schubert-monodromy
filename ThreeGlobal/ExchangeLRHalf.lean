module

public import ThreeGlobal.ExchangeLREvents

/-!
# Balance the two halves by their number of signed shifts

Each distinct length with multiplicity t contributes one factor t+1.
Putting each group on a currently lighter side keeps the two loads
within the maximum single factor of each other.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

def halves : List Group → List Group × List Group
  | [] => ([],[])
  | p::ps =>
    let t := halves ps
    if size t.1 ≤ size t.2 then (p::t.1,t.2) else (t.1,p::t.2)

theorem reunited (ps : List Group) : ((halves ps).1 ++ (halves ps).2).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih =>
    rw [halves]
    dsimp only
    split
    · exact ih.cons p
    exact List.perm_middle.trans (ih.cons p)

theorem restore (l : List ℕ) :
    (expand (halves (blocks l)).1 ++ expand (halves (blocks l)).2).Perm l := by
  have p := List.Perm.flatMap_right (fun u : Group => List.replicate u.2 u.1)
    (reunited (blocks l))
  rw [List.flatMap_append] at p
  exact p.trans (blocks_perm l)

theorem size_cons (p : Group) (ps : List Group) :
    size (p :: ps) = (p.2 + 1) * size ps := rfl

theorem product (ps : List Group) :
    size (halves ps).1 * size (halves ps).2 = size ps := by
  have h := ((reunited ps).map (fun p => p.2+1)).prod_eq
  rw [List.map_append,List.prod_append] at h
  exact h

theorem ratio (ps : List Group) (K : ℕ) (pos : 1 ≤ K)
    (h : ∀ p ∈ ps, p.2 + 1 ≤ K) :
    size (halves ps).1 ≤ K * size (halves ps).2 ∧
    size (halves ps).2 ≤ K * size (halves ps).1 := by
  induction ps with
  | nil => change 1 ≤ K*1 ∧ 1 ≤ K*1; simp [pos]
  | cons p ps ih =>
    obtain ⟨l,r⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hp := h p (List.mem_cons_self ..)
    rw [halves]
    dsimp only
    split
    next e =>
      simp only [size_cons]
      exact ⟨Nat.mul_le_mul hp e, r.trans (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (by omega)))⟩
    next e =>
      simp only [size_cons]
      exact ⟨l.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))),
        Nat.mul_le_mul hp (le_of_not_ge e)⟩

def traffic (l : List ℕ) : ℕ :=
  size (halves (blocks l)).1 + size (halves (blocks l)).2

theorem traffic_sq (l : List ℕ) (K : ℕ) (pos : 1 ≤ K)
    (h : ∀ a ∈ l, l.count a + 1 ≤ K) : traffic l ^ 2 ≤ 4 * K * work l := by
  have key (p : Group) (hp : p ∈ blocks l) : p.2 + 1 ≤ K := by
    rw [← block_count hp]
    exact h _ (mem_blocks.mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
  obtain ⟨le,ge⟩ := ratio (blocks l) K pos key
  have eq : work l = size (halves (blocks l)).1 * size (halves (blocks l)).2 :=
    (product _).symm
  rw [traffic,eq,pow_two]
  generalize size (halves (blocks l)).1 = a, size (halves (blocks l)).2 = b at *
  rcases Nat.le_total a b with ha|ha
  · calc
      _ ≤ 2*b * (2*b) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (b*b) := by simp only [← Nat.mul_assoc]; rw [Nat.mul_right_comm 2 b 2]
      _ ≤ 4 * (K*a*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b ge)
      _ = _ := by simp only [Nat.mul_assoc]
  · calc
      _ ≤ 2*a * (2*a) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (a*a) := by simp only [← Nat.mul_assoc]; rw [Nat.mul_right_comm 2 a 2]
      _ ≤ 4 * (K*b*a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right a le)
      _ = _ := by rw [Nat.mul_right_comm K b a]; simp only [Nat.mul_assoc]

theorem traffic_general (l : List ℕ) :
    traffic l ^ 2 ≤ 4 * (l.length+1) * (2^l.length) :=
  (traffic_sq l (l.length+1) (by omega)
    fun a _ => Nat.add_le_add_right (List.count_le_length ..) _).trans
      (Nat.mul_le_mul_left _ (work_le_pow l))

end ThreePlane.Compute.LR.Signed.MITM
