module

public import ThreeGlobal.ExchangeOppositePair

/-!
# Exhaustion of the cases with at most two nonempty partitions

The total-area condition forces every complementary pair of rows
to fill the width exactly when only two labels are active and
no obstruction is found. An empty label imposes tautological
conditions. The cases with zero or one active labels have
singleton solution sets by linear algebra alone.
-/

@[expose] public section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality

variable {ι : Type} [Fintype ι] {n k m : ℕ} {i j : ι} {a : ι → Fin k → ℕ}

/-- Distinct labels are tested even if their partitions are identical. -/
abbrev Fits (m : ℕ) (a : ι → Fin k → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ r, a i r + a j r.rev ≤ m

def support (a : ι → Fin k → ℕ) : Finset ι :=
  Finset.univ.filter fun i => ∃ r, a i r ≠ 0

@[simp] theorem mem_support : i ∈ support a ↔ ∃ r, a i r ≠ 0 := by
  simp [support]

theorem outside (h : i ∉ support a) : ∀ r, a i r = 0 := by
  simpa using h

private theorem fill (w : Fin k → ℕ) (le : ∀ r, w r ≤ m)
    (eq : ∑ r, w r = k*m) : ∀ r, w r = m := by
  have t := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := w) (g := fun _ => m) (fun r _ => le r)).mp (by simp [eq])
  exact fun r => t r (Finset.mem_univ _)

private theorem no_conditions (K : Type) [Field K] (s : Shape a n m)
    (empty : support a = ∅) (e : k*m = 0) : genericDegree K n m a = 1 := by
  let g := geometricCell K ι n
  have sol : ∀ H, finrank (Generic K ι n) ↥(H : Submodule (Generic K ι n)
      (Fin n → Generic K ι n)) = k → Solution g a m H :=
    fun _ dim => ⟨dim,fun l r => empty_step g s.size dim l r (outside (by simp [empty]) r)⟩
  apply Nat.card_eq_one_iff_exists.mpr
  rcases Nat.mul_eq_zero.mp e with h | h
  · refine ⟨⟨⊥,sol _ (by simp [h])⟩,fun P => Subtype.ext ?_⟩
    exact Submodule.finrank_eq_zero.mp (P.property.1.trans h)
  have eq : finrank (Generic K ι n) (Fin n → Generic K ι n) = k := by
    rw [finrank_pi,Fintype.card_fin,s.size,h,add_zero]
  refine ⟨⟨⊤,sol _ ((finrank_top ..).trans eq)⟩,fun P => Subtype.ext ?_⟩
  exact Submodule.eq_top_of_finrank_eq (P.property.1.trans eq.symm)

private theorem full_rectangle (K : Type) [Field K] (s : Shape a n m)
    (hi : support a = {i}) (full : ∀ r, a i r = m) :
    genericDegree K n m a = 1 := by
  let g := geometricCell K ι n
  let H := flag (g i) k
  have hn := s.size
  have dim : finrank (Generic K ι n) H = k := (flag_dim ..).trans (min_eq_left (by omega))
  have step (r : Fin k) : steps g a m i r = flag (g i) (r.val+1) := by
    rw [steps,prescribedPivots,full]
    congr 1
    omega
  have sol : Solution g a m H := by
    refine ⟨dim,fun l r => ?_⟩
    by_cases h : l = i
    · subst l
      rw [step,inf_eq_right.mpr (flag_mono _ r.isLt),flag_dim]
      omega
    exact empty_step g hn dim l r (outside (by simp [hi,h]) r)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨H,sol⟩,fun P => Subtype.ext ?_⟩
  obtain ⟨q,_⟩ := mem_support.mp (show i ∈ support a by simp [hi])
  have := q.isLt
  let u : Fin k := ⟨k-1,by omega⟩
  have hu : u.val+1 = k := by dsimp [u]; omega
  have h := P.property.2 i u
  rw [step,hu] at h
  have eq : P.val ⊓ H = H := Submodule.eq_of_le_of_finrank_le inf_le_right (dim.trans_le h)
  symm
  exact Submodule.eq_of_le_of_finrank_eq (eq.symm.le.trans inf_le_left)
    (dim.trans P.property.1.symm)

/-- For at most two nonempty labels, passing all pair tests suffices. -/
theorem small (K : Type) [Field K] (s : Shape a n m) (h : Fits m a)
    (few : (support a).card ≤ 2) : genericDegree K n m a = 1 := by
  classical
  have ar : (∑ l ∈ support a, ∑ r, a l r) = k*m :=
    (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl =>
      Finset.sum_eq_zero (fun r _ => outside hl r))).trans s.area
  have sizes : (support a).card = 0 ∨ (support a).card = 1 ∨
      (support a).card = 2 := by omega
  rcases sizes with h0 | h1 | h2
  · have e := Finset.card_eq_zero.mp h0
    rw [e,Finset.sum_empty] at ar
    exact no_conditions K s e ar.symm
  · obtain ⟨l,e⟩ := Finset.card_eq_one.mp h1
    rw [e,Finset.sum_singleton] at ar
    exact full_rectangle K s e (fill _ (s.bound l) ar)
  obtain ⟨l,t,hlt,e⟩ := Finset.card_eq_two.mp h2
  rw [e,Finset.sum_pair hlt] at ar
  apply complementary K s hlt
  · apply fill _ (h l t hlt)
    rw [Finset.sum_add_distrib]
    exact (congrArg (fun x => (∑ r, a l r) + x) (Equiv.sum_comp Fin.revPerm (a t))).trans ar
  intro u hl ht
  exact outside (by simp [e,hl,ht])

/-- Two complementary conditions leave no area for any other label. -/
theorem complementary_other (s : Shape a n m) (hij : i ≠ j)
    (comp : ∀ r, a i r + a j r.rev = m) :
    ∀ l, l ≠ i → l ≠ j → ∀ r, a l r = 0 := by
  classical
  have ar : (∑ r, a i r) + ∑ r, a j r = k*m := by
    have w : (∑ r, (a i r + a j r.rev)) = k*m := by simp [comp]
    rw [Finset.sum_add_distrib] at w
    exact (congrArg (fun x => (∑ r, a i r) + x) (Equiv.sum_comp Fin.revPerm (a j))).symm.trans w
  intro l hli hlj r
  have h : l ∉ ({i,j} : Finset ι) := by simp [hli,hlj]
  have b := Finset.sum_le_sum_of_subset
    (f := fun u => ∑ r, a u r) (Finset.subset_univ (insert l {i,j}))
  rw [Finset.sum_insert h,Finset.sum_pair hij,ar,s.area] at b
  have z : ∑ r, a l r = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp z r (Finset.mem_univ _)

theorem complementary_small (s : Shape a n m) (hij : i ≠ j)
    (comp : ∀ r, a i r + a j r.rev = m) :
    (support a).card ≤ 2 := by
  classical
  have hsub : support a ⊆ {i,j} := by
    intro l hl
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    obtain ⟨r,hr⟩ := mem_support.mp hl
    exact hr (complementary_other s hij comp l h.1 h.2 r)
  exact (Finset.card_le_card hsub).trans (by simp [hij])

end ThreePlane.Compute.Opposite
