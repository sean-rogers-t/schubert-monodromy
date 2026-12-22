module

public import Schubert.BValOrder
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Counting the points contributed by each power chart

In any prescribed small neighborhood of the center, choose a source
disk shaped by the parameter. Near the central value c every other
fiber meets the disk in exactly as many points as the exponent.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {y : Y} {m : ℕ} {c : ℂ}

private theorem count_roots (hm : 0 < m) {t : ℂ} (ht : t ≠ 0) :
    Nat.card {z : ℂ // z ^ m = t} = m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq t hm
  have na : a ≠ 0 := fun e => ht (ha.symm.trans (by rw [e,zero_pow hm.ne']))
  let g : rootsOfUnity m ℂ → {z : ℂ // z ^ m = t} := fun ζ => ⟨ζ.val * a,by
    have h := (mem_rootsOfUnity m _).mp ζ.property
    rw [mul_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,one_mul,ha]⟩
  have inj : Function.Injective g := by
    intro ζ η e
    exact rootsOfUnity.coe_injective (mul_right_cancel₀ na (congrArg Subtype.val e))
  have sur : Function.Surjective g := by
    rintro ⟨z,hz⟩
    have nz : z ≠ 0 := fun e => ht (hz.symm.trans (by rw [e,zero_pow hm.ne']))
    let ζ := Units.mk0 (z/a) (div_ne_zero nz na)
    have hζ : ζ ∈ rootsOfUnity m ℂ := by
      apply (mem_rootsOfUnity m _).mpr
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      change (z/a) ^ m = 1
      rw [div_pow,hz,ha,div_self ht]
    exact ⟨⟨ζ,hζ⟩,Subtype.ext (div_mul_cancel₀ z na)⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)).symm.trans (Complex.card_rootsOfUnity m)

theorem Power.center (h : Power f y c m) : f y = c := by
  obtain ⟨hm,A,hA,eq⟩ := h
  simpa only [hA.1,zero_pow hm.ne',add_zero] using eq.self_of_nhds

theorem Power.isolated (h : Power f y c m) :
    ∀ᶠ x in 𝓝 y, f x = c → x = y := by
  obtain ⟨hm,A,hA,eq⟩ := h
  rw [← hA.2.1,eventually_map]
  filter_upwards [eq] with z hz hit
  have zz : z ^ m = 0 := add_left_cancel (by rw [← hz,hit,add_zero])
  rw [eq_zero_of_pow_eq_zero zz,hA.1]

theorem Power.disk (h : Power f y c m) {U : Set Y} (hU : U ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 y, V ⊆ U ∧
      ∀ᶠ t in 𝓝[≠] c, Nat.card {x : Y // x ∈ V ∧ f x = t} = m := by
  obtain ⟨hm,A,⟨_,ma,W,hW,inj⟩,eq⟩ := h
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), A z ∈ U := mem_map.mp (ma.symm ▸ hU)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (near.and ((eventually_mem_set.mpr hW).and eq))
  let D := Metric.ball (0 : ℂ) r
  have hD : A '' D ∈ 𝓝 y := by
    rw [← ma,mem_map]
    exact mem_of_superset (Metric.ball_mem_nhds 0 hr) (Set.subset_preimage_image A D)
  refine ⟨_,hD,by rintro _ ⟨z,hz,rfl⟩; exact (ball hz).1,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds c (pow_pos hr m))] with t nt ht
  have hit (z : ℂ) (hz : z ^ m = t - c) : z ∈ D := by
    rw [Metric.mem_ball,dist_eq_norm,← hz,norm_pow,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne'] at ht
    simpa [D,Metric.mem_ball] using ht
  let g : {z : ℂ // z ^ m = t - c} → {x : Y // x ∈ A '' D ∧ f x = t} := fun z =>
    ⟨A z,⟨z,hit z z.property,rfl⟩,by rw [(ball (hit z z.property)).2.2,z.property,add_sub_cancel]⟩
  have ig : Function.Injective g := by
    intro v w e
    exact Subtype.ext (inj (ball (hit v v.property)).2.1 (ball (hit w w.property)).2.1
      (congrArg Subtype.val e))
  have sg : Function.Surjective g := by
    rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    exact ⟨⟨z,by rw [← he,(ball hz).2.2,add_sub_cancel_left]⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨ig,sg⟩)).symm.trans
    (count_roots hm (sub_ne_zero.mpr nt))

theorem Power.not_away (h : Power f y c m) : ¬ Away f y c := by
  rintro ⟨U,hU,miss⟩
  obtain ⟨V,_,sub,count⟩ := h.disk hU
  obtain ⟨t,hn,hc⟩ := (miss.and count).exists
  have pos : 0 < Nat.card {x // x ∈ V ∧ f x = t} := hc.symm ▸ h.1
  obtain ⟨x,hx,hit⟩ := (Nat.card_pos_iff.mp pos).1
  exact hn x (sub hx) hit

theorem Away.near (h : Away f y c) : ∀ᶠ x in 𝓝 y, Away f x c := by
  obtain ⟨U,hU,miss⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hU] with x hx
  exact ⟨U,hx,miss⟩

end Schubert.BVal

