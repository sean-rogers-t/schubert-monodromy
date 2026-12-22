module

public import Schubert.BValDegree
public import Schubert.BValPlDet
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed local orders and the resulting global balance

Both Plücker factors are indexed by the same cut. The scalar contains
them to different powers. We allow simultaneous zeros of any number
of factors and keep integer exponents until after summation.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology
open scoped Classical

section Factors
variable {f g : ℂ → ℂ} {a b : ℕ}

theorem UnitOrder.mul (hf : UnitOrder f a) (hg : UnitOrder g b) :
    UnitOrder (fun t => f t * g t) (a+b) := by
  obtain ⟨u,au,nu,eu⟩ := hf
  obtain ⟨v,av,nv,ev⟩ := hg
  refine ⟨_,au.fun_mul av,mul_ne_zero nu nv,?_⟩
  filter_upwards [eu,ev] with t hu hv
  rw [hu,hv,pow_add,mul_mul_mul_comm]

theorem UnitOrder.pow (hf : UnitOrder f a) (n : ℕ) :
    UnitOrder (fun t => f t ^ n) (a*n) := by
  obtain ⟨u,au,nu,eu⟩ := hf
  refine ⟨fun t => u t ^ n,au.pow _,pow_ne_zero _ nu,?_⟩
  filter_upwards [eu] with t ht
  rw [ht,mul_pow,pow_mul]

theorem UnitOrder.prod {ι : Type*} [Fintype ι] {F : ℂ → ι → ℂ} {w : ι → ℕ}
    (h : ∀ i, UnitOrder (fun t => F t i) (w i)) :
    UnitOrder (fun t => ∏ i, F t i) (∑ i, w i) := by
  choose u au nu eu using h
  refine ⟨fun t => ∏ i, u i t,Finset.analyticAt_fun_prod _ (fun i _ => au i),
    Finset.prod_ne_zero_iff.mpr (fun i _ => nu i),?_⟩
  filter_upwards [eventually_all.mpr eu] with t ht
  simp_rw [ht,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

/-- The quotient identity holds at zero as well whenever the denominator
is a unit, even when the numerator vanishes. -/
theorem UnitOrder.div (hf : UnitOrder f a) (hg : UnitOrder g b) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
      (t ≠ 0 ∨ b = 0) → f t / g t = t ^ ((a : ℤ) - b) * u t := by
  obtain ⟨u,au,nu,eu⟩ := hf
  obtain ⟨v,av,nv,ev⟩ := hg
  refine ⟨_,au.fun_div av nv,div_ne_zero nu nv,?_⟩
  filter_upwards [eu,ev] with t hu hv valid
  have pw : t ^ ((a : ℤ) - b) = t ^ a / t ^ b := by
    rcases valid with nt|rfl
    · rw [zpow_sub₀ nt,zpow_natCast,zpow_natCast]
    · simp
  rw [hu,hv,pw,div_mul_div_comm]

end Factors

variable {ι : Type*} [Fintype ι] (i : ι) (b : ι → ℕ) (k m s : ℕ)

def scalar (J : ℂ) (f : ι → ℂ) (p q : ℂ) : ℂ :=
  J * (∏ j, f j) * p ^ m * q ^ k / (q ^ s * (∏ j, f j ^ b j) * f i ^ 2)

def signedOrder (r : ℕ) (w : ι → ℕ) (h : ℕ) : ℤ :=
  (r : ℤ) + ((m : ℤ) + k - s) * h + (∑ j, (1 - (b j : ℤ)) * w j) - 2 * w i

private theorem signed_eq (r : ℕ) (w : ι → ℕ) (h : ℕ) :
    signedOrder i b k m s r w h =
      ((r + (∑ j, w j) + h*m + h*k : ℕ) : ℤ) -
        ((h*s + (∑ j, w j * b j) + w i * 2 : ℕ) : ℤ) := by
  unfold signedOrder
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_ofNat,mul_comm (b _ : ℤ)]
  ring

theorem scalar_order {J p q : ℂ → ℂ} {f : ℂ → ι → ℂ} {r h : ℕ} {w : ι → ℕ}
    (hJ : UnitOrder J r) (hf : ∀ j, UnitOrder (fun t => f t j) (w j))
    (hp : UnitOrder p h) (hq : UnitOrder q h) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
      (t ≠ 0 ∨ (h = 0 ∧ ∀ j, w j = 0)) →
        scalar i b k m s (J t) (f t) (p t) (q t) = t ^ signedOrder i b k m s r w h * u t := by
  have num := ((hJ.mul (UnitOrder.prod hf)).mul (hp.pow m)).mul (hq.pow k)
  have den := ((hq.pow s).mul (UnitOrder.prod (F := fun t j => f t j ^ b j)
    (w := fun j => w j * b j) (fun j => (hf j).pow (b j)))).mul ((hf i).pow 2)
  obtain ⟨u,au,nu,e⟩ := num.div den
  refine ⟨u,au,nu,?_⟩
  filter_upwards [e] with t ht valid
  rw [signed_eq]
  apply ht
  rcases valid with nz|⟨hh,hw⟩
  · exact .inl nz
  · exact .inr (by simp [hh,hw])

variable {Y : Type*}

/-- Sum the local equality on a single finite union of supports. The
formula allows overlapping cuts and arbitrary nonnegative orders. -/
theorem balance_nat (R : Y → ℕ) (W : ι → Y → ℕ) (H : Y → ℕ)
    (hR : Function.HasFiniteSupport R) (hW : ∀ j, Function.HasFiniteSupport (W j))
    (hH : Function.HasFiniteSupport H)
    (hz : (∑ᶠ y, signedOrder i b k m s (R y) (fun j => W j y) (H y)) = 0) :
    (((∑ᶠ y, R y) : ℕ) : ℤ) =
      ((s : ℤ) - k - m) * (((∑ᶠ y, H y) : ℕ) : ℤ) +
        (∑ j, ((b j : ℤ) - 1) * (((∑ᶠ y, W j y) : ℕ) : ℤ)) + 2 * (((∑ᶠ y, W i y) : ℕ) : ℤ) := by
  let U := Function.support R ∪ Function.support H ∪ ⋃ j, Function.support (W j)
  have fin : U.Finite := (Set.Finite.union hR hH).union (Set.finite_iUnion hW)
  let S := fin.toFinset
  have mem (y) : y ∈ S ↔ y ∈ U := fin.mem_toFinset
  have sr : Function.support R ⊆ S := fun y hy => (mem y).mpr (.inl (.inl hy))
  have sh : Function.support H ⊆ S := fun y hy => (mem y).mpr (.inl (.inr hy))
  have sw (j) : Function.support (W j) ⊆ S := fun y hy =>
    (mem y).mpr (.inr (Set.mem_iUnion.mpr ⟨j,hy⟩))
  have sub : Function.support (fun y => signedOrder i b k m s (R y) (fun j => W j y) (H y)) ⊆ S := by
    intro y hy
    by_contra ne
    have zr : R y = 0 := by_contra fun h => ne (sr h)
    have zh : H y = 0 := by_contra fun h => ne (sh h)
    have zw (j) : W j y = 0 := by_contra fun h => ne (sw j h)
    exact hy (by simp [signedOrder,zr,zh,zw])
  rw [finsum_eq_sum_of_support_subset _ sub] at hz
  rw [finsum_eq_sum_of_support_subset _ sr,finsum_eq_sum_of_support_subset _ sh]
  simp_rw [fun j => finsum_eq_sum_of_support_subset _ (sw j)]
  simp only [signedOrder,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] at hz
  rw [Finset.sum_comm (s:=S) (t:=Finset.univ)] at hz
  simp only [← Finset.mul_sum] at hz
  have neg (j) : ((b j : ℤ) - 1) * (∑ y ∈ S, (W j y : ℤ)) =
      -((1 - (b j : ℤ)) * ∑ y ∈ S, (W j y : ℤ)) := by ring
  simp only [Nat.cast_sum,neg,Finset.sum_neg_distrib]
  rw [← sub_eq_zero]
  convert hz using 1
  ring

theorem indicator_finite (A : Set Y) (hA : A.Finite) :
    Function.HasFiniteSupport (fun y => if y ∈ A then 1 else 0 : Y → ℕ) := by
  apply hA.subset
  intro y hy
  by_contra ne
  exact hy (ite_eq_right ne)

theorem indicator_sum (A : Set Y) (hA : A.Finite) :
    (∑ᶠ y, if y ∈ A then (1 : ℕ) else 0) = A.ncard := by
  have sub : Function.support (fun y => if y ∈ A then 1 else 0 : Y → ℕ) ⊆ hA.toFinset := by
    intro y hy
    exact hA.mem_toFinset.mpr (by_contra fun e => hy (ite_eq_right e))
  rw [finsum_eq_sum_of_support_subset _ sub,Set.ncard_eq_toFinset_card _ hA,
    Finset.sum_ite_of_true (fun _ h => hA.mem_toFinset.mp h)]
  simp

/-- Read the formula using the cardinalities of the actual finite
branch and cut sets. No disjointness hypotheses are imposed. -/
theorem balance (R : Set Y) (W : ι → Set Y) (H : Set Y)
    (hR : R.Finite) (hW : ∀ j, (W j).Finite) (hH : H.Finite)
    (hz : (∑ᶠ y, signedOrder i b k m s (if y ∈ R then 1 else 0)
      (fun j => if y ∈ W j then 1 else 0) (if y ∈ H then 1 else 0)) = 0) :
    (R.ncard : ℤ) = ((s : ℤ) - k - m) * H.ncard +
      (∑ j, ((b j : ℤ) - 1) * (W j).ncard) + 2 * (W i).ncard := by
  have eq := balance_nat i b k m s _ (fun j y => if y ∈ W j then 1 else 0) _
    (indicator_finite R hR) (fun j => indicator_finite (W j) (hW j)) (indicator_finite H hH) hz
  simpa only [indicator_sum R hR,indicator_sum H hH,fun j => indicator_sum (W j) (hW j)] using eq

end Schubert.BVal

