module

public import Schubert.PenTopoBasic

@[expose] public section

/-!
# Continuous motion of finite configurations in the plane

Translate near each labeled point with a linearly tapered cutoff.
When the sum of the displacements is less than the cutoff radius,
the correction term has Lipschitz constant strictly less than one.
Hence points outside the configuration remain outside its image.
-/

noncomputable section
namespace Schubert.PenTopo

open Topology Filter Set

variable {ι : Type} [Fintype ι]

private def taper (r : ℝ) (a z : ℂ) : ℝ := max 0 (r - dist z a)

private theorem taper_bound (r : ℝ) (a z w : ℂ) :
    ‖taper r a z - taper r a w‖ ≤ dist z w := by
  have h (x y : ℂ) : taper r a x - taper r a y ≤ dist x y := by
    refine sub_le_iff_le_add.mpr (max_le (add_nonneg dist_nonneg (le_max_left _ _)) ?_)
    have h₁ := le_max_right (0 : ℝ) (r - dist y a)
    have h₂ := (abs_sub_le_iff.mp (abs_dist_sub_le x y a)).2
    unfold taper
    linarith
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨h z w, (h w z).trans_eq (dist_comm ..)⟩

private def shift (r : ℝ) (a b : ι → ℂ) (z : ℂ) : ℂ :=
  z + r⁻¹ • ∑ i, taper r (a i) z • (b i - a i)

private theorem shift_label {r : ℝ} (hr : 0 < r) {a : ι → ℂ}
    (sep : ∀ i j, i ≠ j → r < dist (a i) (a j)) (b : ι → ℂ) (i : ι) :
    shift r a b (a i) = b i := by
  classical
  rw [shift, Finset.sum_eq_single i]
  · rw [taper, dist_self, sub_zero, max_eq_right hr.le, inv_smul_smul₀ hr.ne', add_sub_cancel]
  · intro j _ hji
    rw [taper, max_eq_left (sub_nonpos.mpr (sep i j hji.symm).le), zero_smul]
  · simp

private theorem shift_injective {r : ℝ} (hr : 0 < r) {a b : ι → ℂ}
    (small : ∑ i, ‖b i - a i‖ < r) : Function.Injective (shift r a b) := by
  intro z w eq
  by_contra ne
  let D (x : ℂ) := ∑ i, taper r (a i) x • (b i - a i)
  have h : w - z = r⁻¹ • (D z - D w) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm _ z]
    exact eq.symm
  have bound : ‖D z - D w‖ ≤ dist z w * ∑ i, ‖b i - a i‖ := by
    dsimp only [D]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply norm_sum_le_of_le
    intro i _
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (taper_bound ..) (norm_nonneg _)
  have d : ‖D z - D w‖ < r * dist z w :=
    bound.trans_lt ((mul_lt_mul_of_pos_left small (dist_pos.mpr ne)).trans_eq (mul_comm _ _))
  have h' := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, dist_comm] at h'
  exact (lt_irrefl (dist z w)) (h'.trans_lt ((inv_mul_lt_iff₀ hr).2 d))

private theorem separated (a : ι → ℂ) (inj : Function.Injective a) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → r < dist (a i) (a j) := by
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → r < dist (a i) (a j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    · exact (eventually_lt_nhds (dist_pos.mpr (inj.ne h)) |>.filter_mono
        nhdsWithin_le_nhds).mono fun _ hl _ => hl
  exact ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and ev).exists

/-- A small neighborhood where every pair of configurations admits a
continuous motion, with the identity chosen for coincident parameters. -/
theorem motion {A : Type*} [TopologicalSpace A] (a : A) {V : Set A} (hv : V ∈ 𝓝 a)
    (p : ι → A → ℂ) (cp : ∀ i, ContinuousOn (p i) V)
    (inj : Function.Injective (fun i => p i a)) :
    ∃ U ∈ 𝓝 a, U ⊆ V ∧ ∃ M : C(U × U × ℂ, ℂ),
      (∀ x z, M (x, x, z) = z) ∧ (∀ x y i, M (x, y, p i x) = p i y) ∧
      (∀ x y, Function.Injective (fun z => M (x, y, z))) := by
  classical
  obtain ⟨r,hr,hsep⟩ := separated (fun i => p i a) inj
  have ct (i) : ContinuousAt (p i) a := (cp i).continuousAt hv
  have hs : ∀ᶠ x in 𝓝 a, ∀ i j, i ≠ j → r < dist (p i x) (p j x) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    · have d : ContinuousAt (fun x => dist (p i x) (p j x)) a :=
        continuous_dist.continuousAt.comp ((ct i).prodMk (ct j))
      exact (continuousAt_const.eventually_lt d (hsep i j h)).mono fun _ hl _ => hl
  have cd : ContinuousAt (fun q : A × A => ∑ i, ‖p i q.2 - p i q.1‖) (a, a) := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (((ct i).comp continuous_snd.continuousAt).sub
      ((ct i).comp continuous_fst.continuousAt)).norm
  have hd : ∀ᶠ q : A × A in 𝓝 (a, a), ∑ i, ‖p i q.2 - p i q.1‖ < r :=
    cd.eventually_lt continuousAt_const (by simpa using hr)
  rw [nhds_prod_eq, eventually_prod_iff] at hd
  obtain ⟨s,hs₁,t,ht₁,hd⟩ := hd
  let U := {x | x ∈ V ∧ (∀ i j, i ≠ j → r < dist (p i x) (p j x)) ∧ s x ∧ t x}
  have hu : U ∈ 𝓝 a := inter_mem hv (hs.and (hs₁.and ht₁))
  have sub : U ⊆ V := fun _ hx => hx.1
  let f (i) : U → ℂ := fun x => p i x.val
  have cf (i) : Continuous (f i) := ((cp i).mono sub).domRestrict
  let m (q : U × U × ℂ) := shift r (fun i => f i q.1) (fun i => f i q.2.1) q.2.2
  have cm : Continuous m := by
    unfold m shift taper
    fun_prop
  refine ⟨U, hu, sub, ⟨m,cm⟩, ?_, ?_, ?_⟩
  · intro x z
    change shift r _ _ z = z
    simp [shift]
  · exact fun x y i => shift_label hr (a := fun i => f i x) x.property.2.1 _ i
  · exact fun x y => shift_injective hr (a := fun i => f i x) (b := fun i => f i y)
      (hd x.property.2.2.1 y.property.2.2.2)

/-- Motion between any two nearby parameters preserves membership in
the punctured fibers. -/
theorem local_motion {B : Type*} [TopologicalSpace B] {G : B → ℂ → Prop}
    (h : LocalLabels G) (a : B) :
    ∃ U ∈ 𝓝 a, ∃ M : C(U × U × ℂ, ℂ),
      (∀ x z, M (x, x, z) = z) ∧ (∀ x y : U, ∀ z, G x z → G y (M (x, y, z))) := by
  obtain ⟨V,hv,ι,fin,p,cp,inj,hp⟩ := h a
  let := Fintype.ofFinite ι
  obtain ⟨U,hu,sub,M,m₀,m₁,mi⟩ := motion a hv p cp inj
  refine ⟨U, hu, M, m₀, ?_⟩
  intro x y z hz
  apply (hp _ (sub y.property) _).mpr
  intro i eq
  exact (hp _ (sub x.property) _).mp hz i (mi x y (eq.trans (m₁ x y i).symm))

end Schubert.PenTopo
