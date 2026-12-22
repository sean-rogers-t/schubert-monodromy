module

public import Schubert.BCellSquare
public import Schubert.BValMatched

@[expose] public section

/-! # Two closed squares with a common equator through the given real values -/

noncomputable section
namespace Schubert.BCell.Square
open Set Metric Topology
open scoped OnePoint Classical

def half (b : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, if b then (x.2 + 1) / 2 else -((x.2 + 1) / 2))

theorem continuous_half (b : Bool) : Continuous (half b) := by
  cases b <;> unfold half <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem half_out {x : ℝ × ℝ} (b : Bool) (hx : x ∈ closedBall 0 1) :
    half b x ∉ ball 0 1 ↔ x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_closedSquare.mp hx
  rw [mem_square]
  cases b <;> simp only [half,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;> grind

theorem half_eq {b b' : Bool} {x y : ℝ × ℝ} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) (h : half b x = half b' y) :
    (b = b' ∧ x = y) ∨ (x = y ∧ x.2 = -1) := by
  have hx' := (mem_closedSquare.mp hx).2.1
  have hy' := (mem_closedSquare.mp hy).2.1
  cases b <;> cases b' <;>
    simp only [half,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at h <;>
    rw [Prod.ext_iff] <;> grind

theorem half_cover {p : ℝ × ℝ} (h : p ∈ ball 0 1) :
    ∃ b x, x ∈ closedBall 0 1 ∧ half b x = p := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_square.mp h
  rcases le_total 0 p.2 with hu|hl
  · refine ⟨true,(p.1,2*p.2-1),mem_closedSquare.mpr ⟨⟨h₁.le,h₂.le⟩,?_⟩,Prod.ext rfl ?_⟩
    · simp only [mem_Icc]
      constructor <;> linarith
    · change (2 * p.2 - 1 + 1) / 2 = p.2
      ring
  · refine ⟨false,(p.1,-2*p.2-1),mem_closedSquare.mpr ⟨⟨h₁.le,h₂.le⟩,?_⟩,Prod.ext rfl ?_⟩
    · simp only [mem_Icc]
      constructor <;> linarith
    · change -((-2 * p.2 - 1 + 1) / 2) = p.2
      ring

variable {X : Type} [TopologicalSpace X] (e : OnePoint ℂ ≃ₜ X)

def face (b : Bool) (x : ℝ × ℝ) : X := e (wrap (half b x))

theorem continuous_face (b : Bool) : Continuous (face e b) :=
  e.continuous.comp (continuous_wrap.comp (continuous_half b))

theorem face_equator (b : Bool) (t : ℝ) : face e b (t,-1) = e (wrap (t,0)) := by
  cases b <;> simp [face,half]

theorem face_eq_infty {x : ℝ × ℝ} (b : Bool) (hx : x ∈ closedBall 0 1) :
    face e b x = e ∞ ↔ x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1 := by
  rw [face,e.injective.eq_iff,wrap_eq_infty,half_out b hx]

theorem face_end : face e true (-1,-1) = e ∞ :=
  (face_eq_infty e true (by norm_num [mem_closedSquare])).mpr (.inl rfl)

theorem face_cover (z : X) : ∃ b x, x ∈ closedBall 0 1 ∧ face e b x = z := by
  obtain ⟨y,rfl⟩ := e.surjective z
  induction y using OnePoint.rec with
  | infty => exact ⟨true,(-1,-1),by norm_num [mem_closedSquare],face_end e⟩
  | coe w =>
    obtain ⟨b,x,hx,h⟩ := half_cover (p := compress w) (by rw [← range_compress]; exact mem_range_self _)
    exact ⟨b,x,hx,by rw [face,h,wrap_compress]⟩

theorem real_cover (z : ℂ) (hz : z.im = 0) :
    ∃ t ∈ Ioo (-1) 1, face e true (t,-1) = e z := by
  refine ⟨(squeeze z.re).val,(squeeze z.re).property,?_⟩
  rw [face_equator]
  have h : compress z = ((squeeze z.re).val,0) := by simp [compress,hz]
  rw [← h,wrap_compress]

theorem equator_inj : InjOn (fun t => face e true (t,-1)) (Ioo (-1) 1) := by
  intro s hs t _ h
  simp only [face_equator,e.injective.eq_iff] at h
  rcases wrap_eq h with h|h
  · exact congrArg Prod.fst h
  exact (h.1 (mem_square.mpr ⟨hs,by norm_num⟩)).elim

/-- The inverse image of a finite set of ordinary affine real points along
the bottom side gives exactly the same number of interior subdivision marks. -/
theorem exists_hemispheres (D : Set X) (hD : D.Finite) (hne : e ∞ ∉ D)
    (he : ∀ z : ℂ, e z ∈ D → z.im = 0) :
    ∃ T : Finset ℝ, BVal.Hemispheres D T (face e) ∧
      D ⊆ (fun t => face e true (t,-1)) '' (↑T : Set ℝ) := by
  let S : Set ℝ := {t | t ∈ Ioo (-1) 1 ∧ face e true (t,-1) ∈ D}
  have h : BijOn (fun t => face e true (t,-1)) S D := by
    refine ⟨fun _ h => h.2,(equator_inj e).mono (fun _ h => h.1),?_⟩
    intro z hz
    obtain ⟨y,rfl⟩ := e.surjective z
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
      (show y ≠ ∞ by rintro rfl; exact hne hz)
    obtain ⟨t,ht,ht'⟩ := real_cover e w (he w hz)
    exact ⟨t,⟨ht,ht'.symm ▸ hz⟩,ht'⟩
  have hs := h.finite_iff_finite.mpr hD
  refine ⟨hs.toFinset,?_,by rw [hs.coe_toFinset]; exact h.surjOn⟩
  refine ⟨fun t ht => (hs.mem_toFinset.mp ht).1,?_,?_,?_,?_,?_,face_cover e⟩
  · exact (ncard_eq_toFinset_card _ hs).symm.trans h.ncard_eq
  · intro t _
    rw [face_equator,face_equator]
  · intro t ht
    rw [hs.mem_toFinset]
    refine ⟨fun htD => ⟨?_,htD⟩,fun h => h.2⟩
    by_contra hn
    have hc : (t,(-1:ℝ)) ∈ closedBall 0 1 := mem_closedSquare.mpr ⟨ht,by norm_num⟩
    have hi : face e true (t,-1) = e ∞ := by
      apply (face_eq_infty e true hc).mpr
      simp only [mem_Icc,mem_Ioo] at hn ht
      grind
    exact hne (hi ▸ htD)
  · intro b x hx h
    rw [face_end]
    exact (face_eq_infty e b hx).mpr h
  · intro b b' x y hx hy h
    rcases wrap_eq (e.injective h) with h|⟨hu,hv⟩
    · exact (half_eq hx hy h).imp_right Or.inl
    exact .inr (.inr ⟨(half_out b hx).mp hu,(half_out b' hy).mp hv⟩)

end Schubert.BCell.Square
