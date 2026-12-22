module

public import Schubert.BCellTopology
public import Schubert.BCellGaps
public import Schubert.BCellHalves

@[expose] public section

/-! # A cellular sphere with prescribed branch vertices

Split the compressed plane along the real axis. Mark the given real values
and infinity as vertices, and take the complementary intervals on this
equator as edges. There are precisely two open faces.
-/

noncomputable section
namespace Schubert.BCell
open Set Metric Topology Gap
open scoped OnePoint

variable {X : Type}

namespace Equator
variable {D : Set X} {T : Finset ℝ} {F : Bool → ℝ × ℝ → X}
    (H : BVal.Hemispheres D T F)

def line (_ : BVal.Hemispheres D T F) (t : ℝ) : X := F true (t,-1)

def vertex (a : Option ↥T) : X := line H (left a)

def edge (a : Option ↥T) (x : ℝ) : X := line H (arc H.inside a x)

theorem base_closed {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (t,(-1:ℝ)) ∈ closedBall 0 1 := mem_closedSquare.mpr ⟨ht,by norm_num⟩

include H in
theorem left_closed (a : Option ↥T) : left a ∈ Icc (-1) 1 :=
  ⟨(left_bounds H.inside a).1,(left_bounds H.inside a).2.le⟩

theorem line_eq {s t : ℝ} (hs : s ∈ Icc (-1) 1) (ht : t ∈ Icc (-1) 1)
    (h : line H s = line H t) :
    s = t ∨ ((s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1)) := by
  rcases H.same true true _ _ (base_closed hs) (base_closed ht) h with ⟨_,e⟩|⟨e,_⟩|⟨u,v⟩
  · exact .inl (congrArg Prod.fst e)
  · exact .inl (congrArg Prod.fst e)
  · exact .inr (by norm_num at u v; exact ⟨u,v⟩)

theorem line_inj {s t : ℝ} (hs : s ∈ Ioo (-1) 1) (ht : t ∈ Icc (-1) 1)
    (h : line H s = line H t) : s = t := by
  rcases line_eq H (Ioo_subset_Icc_self hs) ht h with e|⟨e|e,_⟩
  · exact e
  · exact (hs.1.ne' e).elim
  · exact (hs.2.ne e).elim

theorem vertex_inj : Function.Injective (vertex H) := by
  intro a b h
  apply left_inj H.inside
  rcases line_eq H (left_closed H a) (left_closed H b) h with e|⟨u,v⟩
  · exact e
  have ha := (left_bounds H.inside a).2.ne
  have hb := (left_bounds H.inside b).2.ne
  exact (u.resolve_right ha).trans (v.resolve_right hb).symm

theorem edge_cont [TopologicalSpace X] (hF : ∀ b, Continuous (F b)) (a : Option ↥T) :
    Continuous (edge H a) :=
  (hF true).comp ((continuous_arc H.inside a).prodMk continuous_const)

theorem edge_gap (a : Option ↥T) {x : ℝ} (hx : x ∈ ball 0 1) :
    arc H.inside a x ∈ Ioo (-1) 1 ∧ arc H.inside a x ∉ T :=
  gap_inside H.inside (arc_mem H.inside a hx)

theorem edge_inj (a b : Option ↥T) {x y : ℝ} (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (h : edge H a x = edge H b y) : a = b ∧ x = y := by
  have e := line_inj H (edge_gap H a hx).1
    (Ioo_subset_Icc_self (edge_gap H b hy).1) h
  have he : a = b := gap_unique H.inside (arc_mem H.inside a hx)
    (e.symm ▸ arc_mem H.inside b hy)
  subst b
  exact ⟨rfl,arc_inj H.inside a e⟩

theorem edge_ne_vertex (a : Option ↥T) {x : ℝ} (hx : x ∈ ball 0 1)
    (v : Option ↥T) : edge H a x ≠ vertex H v := by
  intro h
  obtain ⟨hi,hn⟩ := edge_gap H a hx
  have he := line_inj H hi (left_closed H v) h
  rcases left_mem v with hv|hv
  · exact hi.1.ne' (he.trans hv)
  exact hn (he.symm ▸ hv)

theorem line_end : line H 1 = vertex H none :=
  H.collapse true (1,-1) (by norm_num [mem_closedSquare]) (.inr (.inl rfl))

theorem edge_boundary (a : Option ↥T) {x : ℝ} (hx : x ∈ sphere 0 1) :
    edge H a x ∈ range (vertex H) := by
  rw [Real.sphere_eq_pair _ zero_le_one,zero_sub,zero_add] at hx
  rcases hx with (rfl|h)
  · rw [edge,arc_left]
    exact ⟨a,rfl⟩
  · have e : x = 1 := h
    rw [e,edge,arc_right]
    rcases (right_spec H.inside a).1 with hr|hr
    · rw [hr,line_end]
      exact mem_range_self _
    exact ⟨some ⟨_,hr⟩,rfl⟩

theorem line_covered {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    line H t ∈ range (vertex H) ∨ ∃ k, line H t ∈ edge H k '' ball 0 1 := by
  rcases ht.1.eq_or_lt with e|u
  · exact .inl ⟨none,by rw [← e]; rfl⟩
  rcases ht.2.eq_or_lt with e|v
  · rw [e,line_end]
    exact .inl (mem_range_self _)
  by_cases h : t ∈ T
  · exact .inl ⟨some ⟨t,h⟩,rfl⟩
  obtain ⟨a,ha⟩ := exists_gap H.inside ⟨u,v⟩ h
  rw [← arc_image] at ha
  obtain ⟨x,hx,rfl⟩ := ha
  exact .inr ⟨a,x,hx,rfl⟩

include H in
theorem face_inj (b b' : Bool) {x y : ℝ × ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1)
    (h : F b x = F b' y) : b = b' ∧ x = y := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_square.mp hx
  rcases H.same b b' x y (ball_subset_closedBall hx) hy h with u|⟨_,u⟩|⟨u,_⟩
  · exact u
  · exact (h₃.ne' u).elim
  · grind

theorem face_ne_line (b : Bool) {x : ℝ × ℝ} (hx : x ∈ ball 0 1)
    {t : ℝ} (ht : t ∈ Icc (-1) 1) : F b x ≠ line H t := by
  intro h
  have he := (face_inj H b true hx (base_closed ht) h).2
  exact (mem_square.mp hx).2.1.ne' (congrArg Prod.snd he)

theorem face_boundary (b : Bool) {x : ℝ × ℝ} (hx : x ∈ sphere 0 1) :
    F b x ∈ range (vertex H) ∨ ∃ k, F b x ∈ edge H k '' ball 0 1 := by
  have hc := sphere_subset_closedBall hx
  have hn : x ∉ ball 0 1 := disjoint_left.mp sphere_disjoint_ball hx
  obtain ⟨h₁,h₂⟩ := mem_closedSquare.mp hc
  by_cases he : x.2 = -1
  · have h : F b x = line H x.1 := by
      conv => lhs; rw [show x = (x.1,-1) by exact Prod.ext rfl he]
      cases b
      · exact (H.seam _ h₁).symm
      rfl
    rw [h]
    exact line_covered H h₁
  have out : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1 := by
    rw [mem_square] at hn
    simp only [mem_Ioo,mem_Icc] at h₁ h₂ hn
    grind
  exact .inl ⟨none,(H.collapse b x hc out).symm⟩

/-- The two hemispheres give characteristic maps on the sphere. -/
def cells [TopologicalSpace X] [T2Space X] (hF : ∀ b, Continuous (F b)) :
    Cells X (Option ↥T) (Option ↥T) Bool where
  vertex := vertex H
  edge := edge H
  face := F
  vertex_inj := vertex_inj H
  edge_cont a := (edge_cont H hF a).continuousOn
  face_cont b := (hF b).continuousOn
  edge_emb a := embedding_of_closedBall (edge_cont H hF a).continuousOn
    (fun _ hx _ hy h => arc_inj H.inside a (line_inj H (edge_gap H a hx).1
      (arc_mem_closed H.inside a hy) h))
  face_emb b := embedding_of_closedBall (hF b).continuousOn
    (fun _ hx _ hy h => (face_inj H b b hx hy h).2)
  edge_inj a b _ hx _ hy := edge_inj H a b hx hy
  face_inj a b _ hx _ hy := face_inj H a b hx (ball_subset_closedBall hy)
  edge_ne_vertex a _ hx := edge_ne_vertex H a hx
  face_ne_vertex b _ hx v := face_ne_line H b hx (left_closed H v)
  face_ne_edge b _ hx a _ hy := face_ne_line H b hx (Ioo_subset_Icc_self (edge_gap H a hy).1)
  edge_boundary a _ hx := edge_boundary H a hx
  face_boundary b _ hx := face_boundary H b hx
  covered z := by
    obtain ⟨b,x,hx,rfl⟩ := H.cover z
    rcases (mem_closedBall.mp hx).eq_or_lt with h|h
    · exact (face_boundary H b (mem_sphere.mpr h)).imp_right Or.inl
    exact .inr (.inr ⟨b,x,mem_ball.mpr h,rfl⟩)

end Equator

/-- Two faces, one vertex per distinguished value and one extra ordinary
vertex at infinity, with as many edges as vertices. -/
theorem hemisphere [TopologicalSpace X] [T2Space X] (D : Set X) (hD : D.Finite) (e : OnePoint ℂ ≃ₜ X)
    (hne : e ∞ ∉ D) (he : ∀ z : ℂ, e z ∈ D → z.im = 0) :
    ∃ (T : Finset ℝ) (C : Cells X (Option ↥T) (Option ↥T) Bool),
      D ⊆ range C.vertex ∧ BVal.Hemispheres D T C.face := by
  obtain ⟨T,H,hT⟩ := Square.exists_hemispheres e D hD hne he
  refine ⟨T,Equator.cells H (Square.continuous_face e),?_,H⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := hT hz
  exact ⟨some ⟨t,ht⟩,rfl⟩

end Schubert.BCell
