module

public import Schubert.BValFiber
public import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section

/-!
# Degree zero for a scalar with signed orders on a compact curve

The number of nearby distinct points, omitting the central fiber, is
locally constant in the target value, hence constant on the complex
plane. Near 0 it counts the positive orders with multiplicity. Applying
the same argument to the reciprocal counts the negative orders. The two
generic counts agree near 1. This argument needs no global manifold
structure, no choice of transition functions, and no connectedness of
the source.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {n : Y → ℤ}

/-- Local constancy of generic counts. The value of g at the exceptional
center itself is immaterial, even if its fiber is infinite. -/
private theorem uniform {g d : ℂ → ℕ}
    (hd : ∀ c, ∀ᶠ t in 𝓝[≠] c, g t = d c) (a b : ℂ) : d a = d b := by
  have loc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (hd x))]
      with y hy
    by_cases e : y = x
    · rw [e]
    have miss : ∀ᶠ t in 𝓝 y, t ∈ ({x} : Set ℂ)ᶜ := isOpen_compl_singleton.mem_nhds e
    obtain ⟨t,ht,hx,ne⟩ := ((hd y).and ((hy.and miss).filter_mono nhdsWithin_le_nhds)).exists
    exact ht.symm.trans (hx ne)
  exact loc.apply_eq_of_preconnectedSpace a b

theorem weights (h : ∀ y, LocalOrder f y (n y)) (c : ℂ) :
    ∃ m : Y → ℕ, Weights f c m := by
  have e (y : Y) : ∃ m, (m = 0 ∧ Away f y c) ∨ Power f y c m := by
    rcases (h y).cases c with miss|⟨m,p⟩
    · exact ⟨0,.inl ⟨rfl,miss⟩⟩
    · exact ⟨m,.inr p⟩
  choose m hm using e
  exact ⟨m,hm⟩

theorem zero_weights (h : ∀ y, LocalOrder f y (n y)) :
    Weights f 0 (fun y => (n y).toNat) := fun y => (h y).at_zero

variable [CompactSpace Y]

theorem finite_support (h : ∀ y, LocalOrder f y (n y)) : Function.HasFiniteSupport n := by
  have p := (zero_weights h).finite
  have q := (zero_weights (fun y => (h y).inv)).finite
  have eq : n = (fun y => ((n y).toNat : ℤ)) - (fun y => ((-n y).toNat : ℤ)) :=
    funext fun y => (Int.toNat_sub_toNat_neg (n y)).symm
  exact eq.symm ▸ (p.comp (g := ((↑) : ℕ → ℤ)) rfl).sub (q.comp (g := ((↑) : ℕ → ℤ)) rfl)

variable [T2Space Y]

/-- The nearby distinct fiber cardinal is independent of the target
value, including zero. Its value is the sum of the positive orders. -/
theorem generic_count (h : ∀ y, LocalOrder f y (n y)) (c : ℂ) :
    ∀ᶠ t in 𝓝[≠] c, Nat.card {x // f x = t} = ∑ᶠ y, (n y).toNat := by
  choose m hm using weights h
  let d (b : ℂ) := ∑ᶠ y, m b y
  have all (b : ℂ) : ∀ᶠ t in 𝓝[≠] b, Nat.card {x // f x = t} = d b := (hm b).count
  obtain ⟨_,ht,hz⟩ := ((all 0).and (zero_weights h).count).exists
  exact (all c).mono fun _ e => e.trans ((uniform all c 0).trans (ht.symm.trans hz))

theorem zeros_eq_poles (h : ∀ y, LocalOrder f y (n y)) :
    (∑ᶠ y, (n y).toNat) = ∑ᶠ y, (-n y).toNat := by
  have inv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using! ((continuousAt_id.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).tendsto).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact fun e => ht (by simpa using (show t⁻¹ = 1 from e))
  obtain ⟨t,ht,hi⟩ := ((generic_count h 1).and
    (inv.eventually (generic_count (fun y => (h y).inv) 1))).exists
  rw [← ht,← hi]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => inv_inj.symm)

/-- The degree of the divisor of a nonzero meromorphic scalar is zero.
The local chart hypotheses admit locally constant nonzero functions. -/
theorem degree_zero (f : Y → ℂ) (n : Y → ℤ) (h : ∀ y, LocalOrder f y (n y)) :
    (∑ᶠ y, n y) = 0 := by
  have p := (zero_weights h).finite
  have q := (zero_weights (fun y => (h y).inv)).finite
  have eq := congrArg (Nat.castAddMonoidHom ℤ) (zeros_eq_poles h)
  rw [map_finsum _ p,map_finsum _ q] at eq
  refine (finsum_congr (fun y => (Int.toNat_sub_toNat_neg (n y)).symm)).trans ?_
  exact (finsum_sub_distrib (p.comp (g := ((↑) : ℕ → ℤ)) rfl)
    (q.comp (g := ((↑) : ℕ → ℤ)) rfl)).trans (sub_eq_zero.mpr eq)


/-- A local expansion whose identity is required off a fixed exceptional
set. In particular the scalar may be undefined geometrically at the
center of the chart. -/
def LocalOrderOff (f : Y → ℂ) (T : Set Y) (y : Y) (m : ℤ) : Prop :=
  ∃ (A : ℂ → Y) (U : Set ℂ), IsOpen U ∧ 0 ∈ U ∧ IsOpenEmbedding (U.domRestrict A) ∧
    A 0 = y ∧ ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), A z ∉ T → f (A z) = z ^ m * u z

omit [CompactSpace Y] in
theorem repair (T : Set Y) (ht : T.Finite) (h : ∀ y, LocalOrderOff f T y (n y)) :
    ∃ g : Y → ℂ, Set.EqOn g f Tᶜ ∧ ∀ y, LocalOrder g y (n y) := by
  choose A U op mem emb at0 u au nu e using h
  let g (y : Y) := (0 : ℂ) ^ n y * u y 0
  have agree : Set.EqOn g f Tᶜ := by
    intro y hy
    simpa only [at0,g] using ((e y).self_of_nhds (by rwa [at0])).symm
  refine ⟨g,agree,fun y => ⟨A y,U y,op y,mem y,emb y,at0 y,u y,au y,nu y,?_⟩⟩
  have hp := param_of_open (op y) (mem y) (emb y) (at0 y)
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), A y z ∉ T \ {y} := by
    rw [← eventually_map (m := A y) (P := fun x => x ∉ T \ {y}),hp.2.1]
    exact ht.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [e y,near,(op y).mem_nhds (mem y)] with z hz hn hu
  by_cases hit : A y z = y
  · have ez : z = 0 := congrArg Subtype.val ((emb y).injective
      (a₁:=⟨z,hu⟩) (a₂:=⟨0,mem y⟩) (hit.trans (at0 y).symm))
    rw [hit,ez]
  · have outside : A y z ∉ T := fun hh => hn ⟨hh,hit⟩
    exact (agree outside).trans (hz outside)

/-- The scalar may be specified only outside a finite exceptional set.
The signed orders, including zero orders at removable indeterminacies,
still sum to zero. -/
theorem degree_zero_off (f : Y → ℂ) (n : Y → ℤ) (T : Set Y) (ht : T.Finite)
    (h : ∀ y, LocalOrderOff f T y (n y)) : (∑ᶠ y, n y) = 0 := by
  obtain ⟨g,_,hg⟩ := repair T ht h
  exact degree_zero g n hg

end Schubert.BVal

