module

public import ThreeGlobal.ExchangePrimeTower
public import ThreeGlobal.ExchangeRecoverRank
public import Mathlib.Data.Nat.Sqrt

/-!
# Candidate levels from the degree and number of off-diagonal centers

The first level is an action on `j`-subsets of an `N`-element set.
Its degree divides the given degree. For singleton subsets it is enough
to try divisors in complementary pairs up to the square root. For larger
subsets the inequality `N.choose 2 ≤ N.choose j` bounds `N` directly.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Exchange.Wreath

abbrev Levels := List (ℕ × ℕ)

def Valid (xs : Levels) := ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1

def Fits (d r : ℕ) (xs : Levels) : Prop :=
  Valid xs ∧ towerDegree xs = d ∧ offDiagonal xs = r

def Eligible (d r : ℕ) (x : ℕ × ℕ) : Prop :=
  1 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.2 ≤ r ∧ x.1.choose x.2 ∣ d

instance (d r : ℕ) (x : ℕ × ℕ) : Decidable (Eligible d r x) := by
  unfold Eligible
  infer_instance

def divisors (d : ℕ) : List ℕ :=
  ((List.range (d.sqrt+1)).filter fun u => u ∣ d).flatMap fun u => [u,d/u]

private theorem mem_divisors {d u : ℕ} (hd : 0 < d) (h : u ∣ d) :
    u ∈ divisors d := by
  obtain ⟨v,e⟩ := h
  have hu : 0 < u := Nat.pos_of_mul_pos_right (e ▸ hd)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (e ▸ hd)
  rw [divisors]
  by_cases le : u ≤ v
  · have hu' : u ≤ d.sqrt := Nat.le_sqrt.mpr (by rw [e]; exact Nat.mul_le_mul_left _ le)
    exact List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le hu'),decide_eq_true ⟨v,e⟩⟩,by simp⟩
  have hv' : v ≤ d.sqrt := Nat.le_sqrt.mpr (by rw [e]; exact Nat.mul_le_mul_right _ (le_of_not_ge le))
  have eq : d/v = u := by rw [e,Nat.mul_div_cancel _ hv]
  exact List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le hv'),decide_eq_true ⟨u,e.trans (Nat.mul_comm _ _)⟩⟩,
    by simp [eq]⟩

private theorem choose_bound {N j d : ℕ} (lo : 2 ≤ j) (hi : 2*j ≤ N)
    (h : N.choose j ≤ d) : N < (2*d).sqrt + 2 := by
  have two : N.choose 2 ≤ N.choose j := by
    induction j, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega) (le_trans (Nat.choose_le_succ_of_lt_half_left (by omega)) h)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))
  have u : 2 * N.choose 2 ≤ 2*d := Nat.mul_le_mul_left 2 (two.trans h)
  rw [Nat.two_mul_choose_two] at u
  have sq : N-1 ≤ (2*d).sqrt :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans u)
  omega

def options (d r : ℕ) : List (ℕ × ℕ) :=
  let singles := (divisors d).map fun u => (u,1)
  let large := (List.range (r-1)).flatMap fun i =>
    (List.range ((2*d).sqrt+2)).map fun u => (u,i+2)
  (singles ++ large).filter fun x => Eligible d r x

theorem mem_options {d r : ℕ} (hd : 0 < d) (x : ℕ × ℕ) :
    x ∈ options d r ↔ Eligible d r x := by
  simp only [options,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases x with ⟨N,j⟩
  rcases h with ⟨lo,hi,le,dvd⟩
  dsimp only at *
  rw [List.mem_append]
  rcases lo.eq_or_lt with h|h
  · subst j
    rw [Nat.choose_one_right] at dvd
    exact .inl (List.mem_map.mpr ⟨N,mem_divisors hd dvd,rfl⟩)
  exact .inr (List.mem_flatMap.mpr ⟨j-2,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨N,List.mem_range.mpr (choose_bound h hi (Nat.le_of_dvd hd dvd)),
      Prod.ext rfl (by dsimp only; omega)⟩⟩)

theorem fits_nil {d r : ℕ} : Fits d r [] ↔ d = 1 ∧ r = 0 := by
  simp [Fits,Valid,towerDegree,offDiagonal,eq_comm]

theorem fits_step {d r : ℕ} (x : ℕ × ℕ) (xs : Levels) :
    Fits d r (x :: xs) ↔ Eligible d r x ∧ Fits (d / x.1.choose x.2) (r - x.2) xs := by
  have ar : towerDegree (x :: xs) = x.1.choose x.2 * towerDegree xs := rfl
  have oi : offDiagonal (x :: xs) = x.2 + offDiagonal xs := rfl
  rw [Fits,ar,oi,Valid,List.forall_mem_cons]
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,good⟩,size,diag⟩
    have pos := Nat.choose_pos (show x.2 ≤ x.1 by omega)
    exact ⟨⟨lo,hi,by omega,⟨_,size.symm⟩⟩,good,
      by rw [← size,Nat.mul_div_cancel_left _ pos],by omega⟩
  rintro ⟨⟨lo,hi,le,dvd⟩,good,eq,off⟩
  exact ⟨⟨⟨lo,hi⟩,good⟩,by rw [eq,Nat.mul_div_cancel' dvd],by omega⟩

end ThreePlane.Compute.LR.Certificate
