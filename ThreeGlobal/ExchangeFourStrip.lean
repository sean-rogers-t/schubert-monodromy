module

public import ThreeGlobal.ExchangeFourCut

/-! Stripping any full-height column before the four-weight reduction. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

theorem strip (K : Type) [Field K] [CharZero K] (s : Shape a (2+(m+1)) (m+1))
    (strict : ∀ i, weight a i < width (m+1) a) (p : ι) (hp : 0 < a p 1) :
    ∃ b : ι → Fin 2 → ℕ, Shape b (2+m) m ∧
      genericDegree K (2+(m+1)) (m+1) a = genericDegree K (2+m) m b ∧
      weight b = weight a ∧ width m b = width (m+1) a := by
  classical
  have bound (i : ι) : a i 0 ≤ m := by
    have le := Finset.single_le_sum (f := fun j => a j 1) (s := Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := strict i
    have := weight_add s i
    have := (areas s).1
    omega
  let r (i : ι) : Fin (m+1) := if i = p then 0 else Fin.last m
  have cost (i : ι) : (m - (r i).val) = if i = p then m else 0 := by
    by_cases e : i = p <;> simp [r,e]
  have value (i : ι) :
      transpose (m+1) (a i) (r i) = if i = p then 2 else 0 := by
    rw [height]
    by_cases e : i = p
    · subst i
      have h0 : 0 < a p 0 := by have := weight_add s p; omega
      simp [r,hp,h0]
    have h1 : a i 1 ≤ m := by have := weight_add s i; have := bound i; omega
    simp [r,e,not_lt_of_ge (bound i),not_lt_of_ge h1]
  have hr : legal a r := by
    constructor
    · simp [cost]
    simp [value]

  obtain ⟨sh,e⟩ := cut_degree K s hr
  have wt : weight (cut a r) = weight a := by
    funext i
    have d0 := cut_entry s r i 0
    have d1 := cut_entry s r i 1
    have wa := weight_add s i
    have wb := weight_add sh i
    have up := bound i
    by_cases h : i = p
    · subst i
      have e0 : (r p).val = 0 := by simp [r]
      rw [e0] at d0 d1
      split_ifs at d0 d1 <;> omega
    have e1 : (r i).val = m := by simp [r,h]
    rw [e1] at d0 d1
    split_ifs at d0 d1 <;> omega
  refine ⟨_,sh,e,wt,?_⟩
  have eq := (areas sh).2
  rw [wt,(areas s).2] at eq
  omega

end ThreePlane.Compute.Four
