module

public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

noncomputable section
namespace Schubert.PenCount
open Filter
open scoped Topology

/-!
# Counting the local branches in a nearby fiber

Rotations of a small nonzero parameter by the roots of unity give distinct
points in the same fiber. The other solutions stay separate by continuity
and the Hausdorff property. The fiber cardinality bounds the exponent.
-/

variable {D : Type*} [TopologicalSpace D] [T2Space D] {n d : ℕ}

private theorem separate {f g : ℂ → D} {x y : D}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 x)) (hg : Tendsto g (𝓝[≠] 0) (𝓝 y)) (h : x ≠ y) :
    ∀ᶠ s in 𝓝[≠] 0, f s ≠ g s := by
  obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds h
  filter_upwards [hf hU, hg hV] with s hs ht
  exact fun he => Set.disjoint_left.mp hd hs (show f s ∈ V from he.symm ▸
    (show g s ∈ V from ht))

private theorem companions {I : Type*} [Finite I] {b : ℂ} (W : I → ℂ → D)
    (cw : ∀ i, ContinuousAt (W i) b) (iw : Function.Injective (fun i => W i b))
    {t : ℂ → ℂ} (ht : Tendsto t (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] 0, Function.Injective (fun i => W i (t s)) := by
  suffices ∀ᶠ s in 𝓝[≠] 0, ∀ i j, W i (t s) = W j (t s) → i = j from
    this.mono fun _ h _ _ => h _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have sep := separate ((cw i).tendsto.comp ht) ((cw j).tendsto.comp ht) (fun e => h (iw e))
  exact sep.mono fun _ hs he => (hs he).elim

private theorem rotation (ζ : rootsOfUnity n ℂ) (s : ℂ) :
    ((ζ.val : ℂ) * s) ^ n = s ^ n := by
  have hz := (mem_rootsOfUnity n _).mp ζ.property
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hz, Units.val_one, one_mul]

/-- A power of order at least two together with `d-2` further branches
in a family of at most `d` points must have order exactly two. -/
theorem bound (hn : 2 ≤ n) (R : ℂ → D → Prop) (b : ℂ)
    (h : ∀ t, Finite {x // R t x} ∧ Nat.card {x // R t x} ≤ d)
    (A : ℂ → D) (ha : ContinuousAt A 0)
    (inj : ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (s ^ n, A s)) U)
    (ra : ∀ᶠ s in 𝓝 (0 : ℂ), R (b + s ^ n) (A s))
    (W : Fin (d - 2) → ℂ → D) (cw : ∀ i, ContinuousAt (W i) b)
    (rw : ∀ i, ∀ᶠ t in 𝓝 b, R t (W i t))
    (iw : Function.Injective (fun i => W i b)) (dis : ∀ i, A 0 ≠ W i b) : n = 2 := by
  have hn' : n ≠ 0 := by omega
  let : NeZero n := ⟨hn'⟩
  obtain ⟨U, hU, hA⟩ := inj
  let t : ℂ → ℂ := fun s => b + s ^ n
  let r : rootsOfUnity n ℂ → ℂ → ℂ := fun ζ s => ζ.val * s
  have hzero : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto t (𝓝[≠] 0) (𝓝 b) := by
    simpa only [zero_pow hn', add_zero] using
      (tendsto_const_nhds (x := b)).add (hzero.pow n)
  have hr (ζ) : Tendsto (r ζ) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (ζ.val : ℂ))).mul hzero
  have hw : ∀ᶠ s in 𝓝[≠] 0, ∀ i, R (t s) (W i (t s)) :=
    eventually_all.mpr fun i => ht.eventually (rw i)
  have hr' : ∀ᶠ s in 𝓝[≠] 0, ∀ ζ, r ζ s ∈ U ∧ R (t s) (A (r ζ s)) := by
    refine eventually_all.mpr fun ζ => ?_
    filter_upwards [hr ζ hU, (hr ζ).eventually ra] with s hs h'
    rw [show (r ζ s) ^ n = s ^ n from rotation ζ s] at h'
    exact ⟨hs, h'⟩
  have hs' : ∀ᶠ s in 𝓝[≠] 0, ∀ ζ i, A (r ζ s) ≠ W i (t s) :=
    eventually_all.mpr fun ζ => eventually_all.mpr fun i =>
      separate (ha.tendsto.comp (hr ζ)) ((cw i).tendsto.comp ht) (dis i)
  have nz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨s, hs, hi, hws, hrs, hsep⟩ :=
    (nz.and ((companions W cw iw ht).and (hw.and (hr'.and hs')))).exists
  let f : rootsOfUnity n ℂ → {x // R (t s) x} := fun ζ => ⟨A (r ζ s), (hrs ζ).2⟩
  let g : Fin (d - 2) → {x // R (t s) x} := fun i => ⟨W i (t s), hws i⟩
  have hf : Function.Injective f := by
    intro ζ η eq
    apply rootsOfUnity.coe_injective
    apply mul_right_cancel₀ hs
    exact hA (hrs ζ).1 (hrs η).1 (Prod.ext ((rotation ζ s).trans (rotation η s).symm)
      (congrArg Subtype.val eq))
  have hg : Function.Injective g := fun _ _ eq => hi (congrArg Subtype.val eq)
  have hsum := hf.sumElim hg (fun ζ i he => hsep ζ i (congrArg Subtype.val he))
  have : Finite {x // R (t s) x} := (h (t s)).1
  have le := (Nat.card_le_card_of_injective _ hsum).trans (h (t s)).2
  rw [Nat.card_sum, Complex.card_rootsOfUnity, Nat.card_fin] at le
  omega

end Schubert.PenCount

