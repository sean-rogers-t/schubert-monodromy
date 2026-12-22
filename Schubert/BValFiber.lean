module

public import Schubert.BValPower

@[expose] public section

/-!
# Counting generic fibers on a compact source

For each target value c, assign a natural multiplicity at every source
point. A point of multiplicity zero misses nearby fibers off c. Positive
multiplicity gives a power chart. Compactness makes the support finite
and exhausts nearby fibers by disjoint charts.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {c : ℂ} {m : Y → ℕ}

def Weights (f : Y → ℂ) (c : ℂ) (m : Y → ℕ) : Prop :=
  ∀ y, (m y = 0 ∧ Away f y c) ∨ Power f y c (m y)

theorem Weights.power (h : Weights f c m) {y : Y} (hy : m y ≠ 0) : Power f y c (m y) :=
  (h y).resolve_left fun e => hy e.1

theorem Weights.away (h : Weights f c m) {y : Y} (hy : m y = 0) : Away f y c :=
  ((h y).resolve_right fun p => p.1.ne' hy).2

theorem Weights.isolated (h : Weights f c m) (y : Y) :
    ∀ᶠ x in 𝓝 y, m x ≠ 0 → x = y := by
  rcases h y with ⟨_,miss⟩ | p
  · filter_upwards [miss.near] with x hx ne
    exact ((h.power ne).not_away hx).elim
  · filter_upwards [p.isolated] with x hx ne
    exact hx (h.power ne).center

variable [CompactSpace Y]

theorem Weights.finite (h : Weights f c m) : Function.HasFiniteSupport m := by
  let U (y : Y) := {x | m x ≠ 0 → x = y}
  obtain ⟨s,cover⟩ := CompactSpace.elim_nhds_subcover U h.isolated
  apply s.finite_toSet.subset
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ y ∈ s, U y by rw [cover]; trivial)
  exact (show x = y from hxy hx).symm ▸ hy

/-- Any collection of source neighborhoods covering the support of
the weights covers the whole fiber at nearby values off c. -/
theorem Weights.exhaust (h : Weights f c m) {A : Set Y}
    (incl : ∀ y, m y ≠ 0 → A ∈ 𝓝 y) :
    ∀ᶠ t in 𝓝[≠] c, ∀ x, f x = t → x ∈ A := by
  have localEx (y : Y) :
      ∃ U ∈ 𝓝 y, ∀ᶠ t in 𝓝[≠] c, ∀ x ∈ U, f x = t → x ∈ A := by
    by_cases hy : m y = 0
    · obtain ⟨U,hu,miss⟩ := h.away hy
      exact ⟨U,hu,miss.mono fun _ ht x hx e => (ht x hx e).elim⟩
    · exact ⟨A,incl y hy,Eventually.of_forall fun _ _ hx _ => hx⟩
  choose U near e using localEx
  obtain ⟨s,cover⟩ := CompactSpace.elim_nhds_subcover U near
  have all : ∀ᶠ t in 𝓝[≠] c, ∀ y ∈ s, ∀ x ∈ U y, f x = t → x ∈ A :=
    (eventually_all_finset s).mpr fun y _ => e y
  filter_upwards [all] with t ht x hit
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ y ∈ s, U y by rw [cover]; trivial)
  exact ht y hy x hxy hit

omit [CompactSpace Y] [TopologicalSpace Y] in
private theorem count_pieces {I : Type*} [Fintype I] (V : I → Set Y) (a : I → ℕ)
    (dis : ∀ {i j x}, x ∈ V i → x ∈ V j → i = j)
    {t : ℂ} (cover : ∀ x, f x = t → x ∈ ⋃ i, V i)
    (count : ∀ i, Nat.card {x : Y // x ∈ V i ∧ f x = t} = a i) (pos : ∀ i, 0 < a i) :
    Nat.card {x // f x = t} = ∑ i, a i := by
  let D (i) := {x : Y // x ∈ V i ∧ f x = t}
  have fin : ∀ i, Finite (D i) := fun i =>
    (Nat.card_pos_iff.mp ((count i).symm ▸ pos i : 0 < Nat.card (D i))).2
  let g : (Σ i, D i) → {x // f x = t} := fun z => ⟨z.2.val,z.2.property.2⟩
  have inj : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have he : x.val = y.val := congrArg Subtype.val e
    have ij : i = j := dis x.property.1 (he.symm ▸ y.property.1)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have sur : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover x hx)
    exact ⟨⟨i,x,hi,hx⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => count i)

variable [T2Space Y]

theorem Weights.count (h : Weights f c m) :
    ∀ᶠ t in 𝓝[≠] c, Nat.card {x // f x = t} = ∑ᶠ y, m y := by
  classical
  let S := Set.Finite.toFinset h.finite
  have mem (x : Y) : x ∈ S ↔ m x ≠ 0 := Set.Finite.mem_toFinset _
  obtain ⟨U,op,dis⟩ := (show (Function.support m).Finite from h.finite).t2_separation
  have p (x : S) := h.power ((mem x).mp x.property)
  choose V near sub cnt using fun x : S =>
    (p x).disk ((op x).2.mem_nhds (op x).1)
  have sep {i j : S} {x : Y} (hi : x ∈ V i) (hj : x ∈ V j) : i = j := by
    apply Subtype.ext
    exact dis.elim ((mem i).mp i.property) ((mem j).mp j.property)
      (fun e => Set.disjoint_left.mp e (sub i hi) (sub j hj))
  have incl (x : Y) (hx : m x ≠ 0) : (⋃ i, V i) ∈ 𝓝 x :=
    mem_of_superset (near ⟨x,(mem x).mpr hx⟩) (Set.subset_iUnion _ _)
  have all : ∀ᶠ t in 𝓝[≠] c, ∀ i : S, Nat.card {x // x ∈ V i ∧ f x = t} = m i :=
    eventually_all.mpr cnt
  filter_upwards [h.exhaust incl,all] with t ht hc
  rw [count_pieces V (fun i => m i) sep ht hc (fun i => (p i).1),finsum_eq_sum _ h.finite]
  exact S.sum_attach m

end Schubert.BVal

