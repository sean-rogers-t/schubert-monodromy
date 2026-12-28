module

public import ThreeGlobal.ExchangeLRJointFastMeet

/-!
# A change at one vertex

A source has exactly one outgoing arrow and at most one incoming arrow.
Changing its dimension alters each Euler weight by the corresponding
successive difference.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

variable {ι L : Type} [Field L] {n : ℕ}

def prior (w : VectorZ ι n) : ArmVertex ι n → ℤ
  | none => 0
  | some (i,j) => Fin.cases 0 (fun a => w (some (i,a.castSucc))) j

@[simp] theorem prior_target (w : VectorZ ι n) (i : ι) (j : Fin n) :
    prior w (armTarget (i,some j)) = w (armSource (i,some j)) := Fin.cases_succ _

theorem source_inj : Function.Injective (armSource : ArmArrow ι n → ArmVertex ι n) := by
  rintro ⟨i,_|j⟩ ⟨k,_|l⟩ h <;> simp [armSource] at h ⊢ <;> grind

theorem target_inj {a b : ArmArrow ι n} (e : armTarget a = armTarget b)
    (h : armTarget b ≠ none) : a = b := by
  rcases a with ⟨i,_|j⟩ <;> rcases b with ⟨k,_|l⟩ <;>
    simp [armTarget] at h e ⊢
  grind

theorem source_ne_center (a : ArmArrow ι n) : armSource a ≠ none := by
  rcases a with ⟨i,_|j⟩ <;> simp [armSource]

theorem source_ne_target (a : ArmArrow ι n) : armSource a ≠ armTarget a := by
  rcases a with ⟨i,_|j⟩
  · simp [armSource,armTarget]
  simp [armSource,armTarget,Fin.ne_of_lt j.castSucc_lt_succ]

variable [Fintype ι]

private theorem incoming (u z : VectorZ ι n) (v : ArmVertex ι n) (hv : v ≠ none)
    (hz : ∀ w, w ≠ v → z w = 0) :
    ∑ a : ArmArrow ι n, u (armSource a) * z (armTarget a) = prior u v * z v := by
  rcases v with _|⟨i,j⟩
  · contradiction
  cases j using Fin.cases with
  | zero =>
    rw [show prior u (some (i,0)) = 0 by simp [prior],zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    refine mul_eq_zero_of_right _ (hz _ ?_)
    rcases a with ⟨k,_|l⟩ <;> simp [armTarget]
  | succ j =>
    let b : ArmArrow ι n := (i,some j)
    change _ = prior u (armTarget b) * z (armTarget b)
    rw [Finset.sum_eq_single b]
    · rw [prior_target]
    · intro a _ h
      exact mul_eq_zero_of_right _ (hz _ fun e => h (target_inj e hv))
    exact fun h => False.elim (h (Finset.mem_univ _))

theorem weight_left (a : ArmArrow ι n) (z w : VectorZ ι n)
    (hz : ∀ v, v ≠ armSource a → z v = 0) :
    euler z w = z (armSource a) * (w (armSource a) - w (armTarget a)) := by
  rw [euler,Finset.sum_eq_single (armSource a),Finset.sum_eq_single a,mul_sub]
  · intro b _ h
    exact mul_eq_zero_of_left (hz _ fun e => h (source_inj e)) _
  · exact fun h => False.elim (h (Finset.mem_univ _))
  · exact fun v _ h => mul_eq_zero_of_left (hz v h) _
  exact fun h => False.elim (h (Finset.mem_univ _))

theorem weight_right (a : ArmArrow ι n) (z w : VectorZ ι n)
    (hz : ∀ v, v ≠ armSource a → z v = 0) :
    euler w z = (w (armSource a) - prior w (armSource a)) * z (armSource a) := by
  rw [euler,incoming w z _ (source_ne_center a) hz,Finset.sum_eq_single (armSource a),sub_mul]
  · exact fun v _ h => mul_eq_zero_of_right _ (hz v h)
  exact fun h => False.elim (h (Finset.mem_univ _))

end ThreePlane.Exchange.Algorithm.Joint.Fast
