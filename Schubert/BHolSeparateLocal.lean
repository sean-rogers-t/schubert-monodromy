module

public import Schubert.BHolData

@[expose] public section

/-!
# Clearing a finite set of simple poles over the affine line

Each marked point contributes a monic linear factor on the base.
The factors may repeat when several poles are in the same fiber.
At a pole above b, the local form of p − b is t^e. After removing
the single pole, a factor t^(e−1) remains.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- On a sufficiently small punctured chart one misses any fixed finite set.
Only local injectivity of the parameter is needed. -/
theorem avoid_finite {S : Set Y} (fin : S.Finite) (y : Y) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), C.s y t ∉ S := by
  obtain ⟨U,hU,inj⟩ := (C.param y).2.2
  let T := U ∩ (C.s y ⁻¹' S)
  have ft : T.Finite := Set.Finite.of_finite_image
    (fin.subset (show C.s y '' T ⊆ S from by rintro _ ⟨t,ht,rfl⟩; exact ht.2))
    (inj.mono Set.inter_subset_left)
  have near : ∀ᶠ t in 𝓝 (0:ℂ), t ∉ T \ {0} :=
    ft.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU,
    near.filter_mono nhdsWithin_le_nhds] with t ne ht out
  exact fun bad => out ⟨⟨ht,bad⟩,ne⟩

omit [TopologicalSpace Y] in
private theorem monic {b : Y → ℂ} {t : ℂ} (ht : t ≠ 0) (T : Finset Y) :
    (∏ z ∈ T, (1 - t*b z)) = t ^ T.card * (∏ z ∈ T, (t⁻¹ - b z)) := by
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun z _ => by rw [mul_sub,mul_inv_cancel₀ ht]

theorem clear_poles (S : Set Y) (fin : S.Finite) (miss : ∀ y ∈ S, C.p y ≠ ∞)
    (f : Y → ℂ) (reg : ∀ y ∉ S, AnalyticAt ℂ (f ∘ C.s y) 0)
    (pole : ∀ y ∈ S, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), f (C.s y t) = u t / t) :
    ∃ g ∈ C.sec S.ncard, ∀ y, C.p y = ∞ → g y = f y := by
  let T := fin.toFinset
  let b (y : Y) := (C.p y).elim (0:ℂ) id
  let P (A : Finset Y) (z : ℂ) := ∏ w ∈ A, (z - b w)
  have poly (A : Finset Y) (y : Y) :
      AnalyticAt ℂ (fun t : ℂ => P A (b y + t ^ C.e y)) 0 := by
    apply Finset.analyticAt_fun_prod (f:=fun w (t:ℂ) => b y + t ^ C.e y - b w)
    intro w _
    fun_prop
  have base (y : Y) (hy : C.p y ≠ ∞) : C.p y = ↑(b y) := by
    cases h : C.p y with
    | infty => exact (hy h).elim
    | coe z => simp [b,h]
  choose u au hu using pole
  let patched (y : Y) (h : y ∈ S) (t : ℂ) :=
    u y h t * t ^ (C.e y - 1) * P (T.erase y) (b y + t ^ C.e y)
  let g (y : Y) := if h : y ∈ S then patched y h 0
    else if C.p y = ∞ then f y else f y * P T (b y)
  have inf (y : Y) (hy : C.p y = ∞) : g y = f y := by
    simp [g,hy,show y ∉ S from fun h => miss y h hy]
  have off (y : Y) (out : y ∉ S) {z : ℂ} (hy : C.p y = ↑z) :
      g y = f y * P T z := by simp [g,out,b,hy]
  rw [Set.ncard_eq_toFinset_card S fin]
  refine ⟨g,?_,inf⟩
  constructor
  · intro y hy
    have coeff := C.finite y (b y) (base y hy)
    have near := eventually_nhdsWithin_iff.mp (C.avoid_finite fin y)
    by_cases hit : y ∈ S
    · have ap : AnalyticAt ℂ (patched y hit) 0 :=
        ((au y hit).fun_mul (analyticAt_id.pow _)).fun_mul (poly _ y)
      apply ap.congr
      filter_upwards [near,coeff,eventually_nhdsWithin_iff.mp (hu y hit)] with t out ht e
      rw [Function.comp_apply]
      by_cases zero : t = 0
      · simp [g,zero,(C.param y).1,hit]
      have mem : y ∈ T := fin.mem_toFinset.mpr hit
      rw [off _ (out zero) ht,e zero]
      unfold patched P
      rw [← Finset.mul_prod_erase T _ mem,
        add_sub_cancel_left,← mul_assoc]
      have pos : 1 ≤ C.e y := by rcases C.degree y with h|h <;> omega
      have pow : t ^ C.e y = t * t ^ (C.e y - 1) := by
        rw [← pow_succ',Nat.sub_add_cancel pos]
      rw [pow,← mul_assoc,div_mul_cancel₀ _ zero]
    apply ((reg y hit).fun_mul (poly T y)).congr
    filter_upwards [near,coeff] with t out ht
    have outside : C.s y t ∉ S := by
      by_cases z : t = 0
      · simpa [z,(C.param y).1] using hit
      exact out z
    exact (off _ outside ht).symm
  intro y hy
  have out : y ∉ S := fun h => miss y h hy
  have ap : AnalyticAt ℂ (fun t : ℂ => ∏ z ∈ T, (1 - t*b z)) 0 := by
    apply Finset.analyticAt_fun_prod (f:=fun z t => 1 - t * b z)
    intro z _
    fun_prop
  apply ((reg y out).fun_mul ap).congr
  filter_upwards [eventually_nhdsWithin_iff.mp (C.infinite y hy),
    eventually_nhdsWithin_iff.mp (C.avoid_finite fin y)] with t ht away
  by_cases z : t = 0
  · simp [z,(C.param y).1,inf y hy]
  rw [ite_eq_right z,off _ (away z) (ht z),monic z,Function.comp_apply]
  exact mul_left_comm _ _ _

end Schubert.BHol.Cover

