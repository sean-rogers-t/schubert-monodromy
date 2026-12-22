module

public import Schubert.BValMatched

@[expose] public section

/-! # Connectedness and finite closed covers

A compatible labeling of a finite closed cover is constant on every
member meeting a preconnected set. We also isolate the three sides
collapsed to infinity in the square parametrization.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric

theorem tags_constant {Y I L : Type*} [TopologicalSpace Y] [Finite I]
    {S : Set Y} (conn : IsPreconnected S) (U : I → Set Y) (tag : I → L)
    (closed : ∀ i, IsClosed (U i)) (cover : ∀ y ∈ S, ∃ i, y ∈ U i)
    (compat : ∀ i j y, y ∈ S → y ∈ U i → y ∈ U j → tag i = tag j)
    (i j : I) (hi : (S ∩ U i).Nonempty) (hj : (S ∩ U j).Nonempty) : tag i = tag j := by
  classical
  by_contra ne
  let A := {u | tag i = tag u}
  let B := Aᶜ
  have ca : IsClosed (⋃ u ∈ A, U u) := A.toFinite.isClosed_biUnion (fun _ _ => closed _)
  have cb : IsClosed (⋃ u ∈ B, U u) := B.toFinite.isClosed_biUnion (fun _ _ => closed _)
  have cov : S ⊆ (⋃ u ∈ A, U u) ∪ (⋃ u ∈ B, U u) := by
    intro y hy
    obtain ⟨u,hu⟩ := cover y hy
    by_cases h : u ∈ A
    · exact .inl (Set.mem_iUnion₂.mpr ⟨u,h,hu⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨u,h,hu⟩)
  obtain ⟨x,hx,xi⟩ := hi
  obtain ⟨z,hz,zj⟩ := hj
  obtain ⟨y,hy,ya,yb⟩ := isPreconnected_closed_iff.mp conn _ _ ca cb cov
    ⟨x,hx,Set.mem_iUnion₂.mpr ⟨i,rfl,xi⟩⟩ ⟨z,hz,Set.mem_iUnion₂.mpr ⟨j,ne,zj⟩⟩
  obtain ⟨u,hu,hit⟩ := Set.mem_iUnion₂.mp ya
  obtain ⟨v,hv,hit'⟩ := Set.mem_iUnion₂.mp yb
  exact hv ((show tag i = tag u from hu).trans (compat u v y hy hit hit'))

theorem constant_of_finite {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
    {S : Set Y} (conn : IsPreconnected S) {f : Y → Z} (cf : ContinuousOn f S)
    {T : Set Z} (ht : T.Finite) (hit : ∀ x ∈ S, f x ∈ T) {x y : Y} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  have : Finite T := ht
  let U (a : T) := ({a.val} : Set Z)
  apply tags_constant (conn.image f cf) U Subtype.val (fun _ => isClosed_singleton)
    _ _ ⟨f x,hit x hx⟩ ⟨f y,hit y hy⟩
    ⟨f x,⟨x,hx,rfl⟩,rfl⟩ ⟨f y,⟨y,hy,rfl⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨f z,hit z hz⟩,rfl⟩
  · intro i j z _ hi hj
    exact (show z = i.val from hi).symm.trans hj

abbrev square : Set (ℝ × ℝ) := closedBall 0 1
abbrev segment : Set ℝ := Icc (-1) 1

theorem mem_square (x : ℝ × ℝ) : x ∈ square ↔ x.1 ∈ segment ∧ x.2 ∈ segment := by
  rw [square,mem_closedBall,Prod.dist_eq,max_le_iff,Prod.fst_zero,Prod.snd_zero]
  simp only [← mem_closedBall,Real.closedBall_eq_Icc,zero_sub,zero_add,segment]

theorem left_end : (-1 : ℝ) ∈ segment := left_mem_Icc.mpr (neg_le_self zero_le_one)
theorem right_end : (1 : ℝ) ∈ segment := right_mem_Icc.mpr (neg_le_self zero_le_one)
theorem edge_mem {t : ℝ} (ht : t ∈ segment) : (t,-1) ∈ square :=
  (mem_square _).mpr ⟨ht,left_end⟩

def sides : Set (ℝ × ℝ) :=
  {x | x ∈ square ∧ (x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1)}

theorem sides_connected : IsPreconnected sides := by
  let l := {(-1 : ℝ)} ×ˢ segment
  let r := {(1 : ℝ)} ×ˢ segment
  let u := segment ×ˢ {(1 : ℝ)}
  have h₁ : IsPreconnected (l ∪ u) :=
    IsPreconnected.union (-1,1) ⟨rfl,right_end⟩ ⟨left_end,rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton)
  have h₂ : IsPreconnected (l ∪ u ∪ r) :=
    IsPreconnected.union (1,1) (.inr ⟨right_end,rfl⟩) ⟨rfl,right_end⟩ h₁
      (isPreconnected_singleton.prod isPreconnected_Icc)
  suffices sides = l ∪ u ∪ r by rwa [this]
  ext ⟨x,y⟩
  simp only [sides,mem_ofPred,mem_square,l,u,r,mem_union,mem_prod,mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,e|e|e⟩
    · exact .inl (.inl ⟨e,hy⟩)
    · exact .inr ⟨e,hy⟩
    · exact .inl (.inr ⟨hx,e⟩)
  · rintro ((⟨rfl,hy⟩|⟨hx,rfl⟩)|⟨rfl,hy⟩)
    · exact ⟨⟨left_end,hy⟩,.inl rfl⟩
    · exact ⟨⟨hx,right_end⟩,.inr (.inr rfl)⟩
    · exact ⟨⟨right_end,hy⟩,.inr (.inl rfl)⟩

end Schubert.BVal

