module

public import Schubert.PresentationPieri

@[expose] public section

/-!
# Top products in the integral quotient

Every allowed product is a multiple of the rectangular Schur class.
The multiple is uniquely determined, since that class integrates to one.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


theorem terminal {x : Fin k → ℕ} (anti : Antitone x) (total : ∑ i, x i = k*m) :
    ∃ z : ℤ, mk k m (schur (weight x)) = z • point k m := by
  by_cases bound : ∀ i, x i ≤ m
  · have eq : x = fun _ => m := by
      have sum : (∑ i, x i) = ∑ _ : Fin k, m := by simpa using total
      exact funext fun i => (sum_eq_sum_iff_of_le (fun i _ => bound i)).mp sum i (mem_univ _)
    exact ⟨1,by rw [eq,one_smul];rfl⟩
  · push Not at bound
    obtain ⟨j,hj⟩ := bound
    exact ⟨0,by rw [out_of_bounds j hj anti,zero_smul]⟩

variable {ι : Type*} (a : ι → ℕ)

theorem reduce_product (U : Finset ι) (x : Fin k → ℕ) (anti : Antitone x)
    (total : (∑ i, x i) + (∑ i ∈ U, a i) = k*m) :
    ∃ z : ℤ, mk k m (schur (weight x)) * ∏ i ∈ U, sigma k m (a i) = z • point k m := by
  classical
  induction U using Finset.induction_on generalizing x with
  | empty =>
    rw [prod_empty,mul_one]
    exact terminal anti (by simpa using total)
  | @insert i U hi ih =>
    rw [prod_insert hi,← mul_assoc,product_rule anti,sum_mul]
    have each (d : Strip x (a i)) :
        ∃ z : ℤ, mk k m (schur (weight (x+d.val.val))) * ∏ j ∈ U, sigma k m (a j) =
          z • point k m := by
      apply ih _ d.property.anti
      simp only [Pi.add_apply,sum_add_distrib,d.val.property]
      rw [sum_insert hi] at total
      exact (Nat.add_assoc _ _ _).trans total
    choose z hz using each
    exact ⟨∑ d, z d, by rw [Finset.sum_smul]; exact sum_congr rfl fun d _ => hz d⟩

variable [Fintype ι] [NeZero k]

theorem top_multiple (total : ∑ i, a i = k*m) :
    ∏ i, sigma k m (a i) =
      (integrate k m (∏ i, sigma k m (a i))) • point k m := by
  obtain ⟨z,hz⟩ := reduce_product (k:=k) (m:=m) a univ 0
    (fun _ _ _ => le_rfl) (by simpa using total)
  rw [schur_zero,map_one,one_mul] at hz
  rw [hz,map_zsmul,point_degree,show z • (1:ℤ) = z by simp]

theorem point_injective : Function.Injective (fun z : ℤ => z • point k m) := by
  intro x y eq
  have h := congrArg (integrate k m) eq
  change integrate k m (x • point k m) = integrate k m (y • point k m) at h
  rw [map_zsmul,map_zsmul,point_degree] at h
  simpa using h

end Schubert.Presentation
