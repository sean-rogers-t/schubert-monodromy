module

public import ThreeGlobal.ProfileFamily
public import ThreeGlobal.ProfileSupport

/-!
# The free-arrow criterion for the actual Schubert problem

Every independent arrow tuple lies on the open frame chart. The images
of a subrepresentation at the marks are contained in the prescribed
intersections and already have the required dimensions. The finite-fiber
descent therefore gives a pair over the original flag field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Schubert.Descent AlgebraicGeometry CategoryTheory Module ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Trait ThreePlane.Place

variable {K L ι : Type} [Field K] [Field L] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} {s : Shape a n m}
    {h : ι → Fin (n+1) → ℕ}

omit [Fintype ι] in
theorem code_map {E : Type} [Field E] [Algebra K L] [Algebra K E]
    (z : ChainPair h k L) (f : L →ₐ[K] E) :
    code (z.map f.toRingHom) = code z := by
  funext v
  unfold code
  rw [ChainPair.leftAt_map, ChainPair.rightAt_map]
  change finrank E ↥(fieldImage f (z.leftAt v) ⊓ fieldImage f (z.rightAt v)) = _
  rw [← image_inf,fieldImage_finrank]

theorem chain_solution (s : Shape a n m) {x : ↥(strictIndices ι n) → L} {Y : Bases ι n L}
    {ar : ι → Arrows n L} {H : Submodule L (Fin n → L)}
    (e : ar = arms x Y) (g : Good k H) (c : ∀ i, Chain (heights s i) (ar i) H) :
    Solution (cellFrame (cellOver L x)) a m H := by
  subst ar
  refine ⟨finrank_of_good g,fun i j => ?_⟩
  let F := allFrameEquiv ι n L (x,Y) i
  have ht := (c i).image_good F (mark s i j)
  change Good (count (mark s i) (mark s i j)) _ at ht
  rw [count_mark (mark_strict s i)] at ht
  have hl : (c i).image (mark s i j) ≤ H ⊓ steps (cellFrame (cellOver L x)) a m i j := by
    refine le_inf ((c i).image_le _) ?_
    have hi : (c i).image (mark s i j) ≤ (F.val.comp (mark s i j)).mulVecLin.range := by
      rintro _ ⟨v,_,rfl⟩
      exact ⟨v,rfl⟩
    unfold F at hi
    rw [arms_range] at hi
    have he := firstCols_killed _ (cellMatrix_det (padded x) i) (mark s i j)
    change _ ≤ (Matrix.of (cellRows (padded x) a m (i,j))).mulVecLin.ker at he
    rw [ker_of_row_span (rowSpans_cellRows (padded x) a m (i,j))] at he
    exact hi.trans he
  exact (finrank_of_good ht).symm.le.trans (Submodule.finrank_mono hl)

theorem read_pair [CharZero K] [Algebra K L] [IsAlgClosed L] (s : Shape a n m)
    (z : ChainPair (heights s) k L) (hi : AlgebraicIndependent K (entries z.ar)) :
    ∃ P Q : ↥(solutions (geometricCell K ι n) a m),
      code z = expandMarks s (profile P Q) := by
  obtain ⟨x,Z,hz,hx⟩ := frames_of_independent hi
  let P : ↥(solutions (cellFrame (cellOver L x)) a m) :=
    ⟨z.H,chain_solution s hz z.goodH z.left⟩
  let Q : ↥(solutions (cellFrame (cellOver L x)) a m) :=
    ⟨z.P,chain_solution s hz z.goodP z.right⟩
  obtain ⟨U,V,h⟩ := descend_ordinary s hx P Q
  obtain ⟨p,hp,cp⟩ := plane_at_flags (K := K) s P
  obtain ⟨q,hq,cq⟩ := plane_at_flags (K := K) s Q
  have ep := independent_exact s hx p cp
  have eq := independent_exact s hx q cq
  rw [hp] at ep
  rw [hq] at eq
  let u : PlaneLifts a m x P.val Q.val (AlgHom.id K L) :=
    ⟨x,p,q,rfl,cp,cq,(congrArg Grass.raw (mapPlane_id p)).trans hp,
      (congrArg Grass.raw (mapPlane_id q)).trans hq⟩
  have hm : Matches u Z z := ⟨hz,hp.symm,hq.symm⟩
  exact ⟨U,V,(code_eq_expand_ordinary ep eq hm).trans (congrArg (expandMarks s) h.symm)⟩

theorem free_occurrence_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (d : ArmVertex ι n → ℕ) :
    FreeOccurrence K (heights s) k d ↔
      ∃ P Q : ↥(solutions (geometricCell K ι n) a m), d = expandMarks s (profile P Q) := by
  constructor
  · rintro ⟨L,_,_,z,hi,rfl⟩
    let E := AlgebraicClosure L
    let f := IsScalarTower.toAlgHom K L E
    have hf : AlgebraicIndependent K (entries (z.map f.toRingHom).ar) := by
      change AlgebraicIndependent K (entries (fun i => (z.ar i).map f.toRingHom))
      rw [entries_map]
      exact hi.map (f := f) f.injective.injOn
    rw [← code_map z f]
    exact read_pair s _ hf
  rintro ⟨P,Q,rfl⟩
  obtain ⟨L,_,_,F,hc,hi,_⟩ := common_frame K s
  exact ⟨L,inferInstance,inferInstance,F P Q,hi P Q,hc P Q⟩

/-- Polynomial dominance is necessary and sufficient, even for an empty
problem. Taking the diagonal recovers a test for positivity. -/
theorem test_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (d : ArmVertex ι n → ℕ) :
    Test K (heights s) k d ↔
      ∃ P Q : ↥(solutions (geometricCell K ι n) a m), d = expandMarks s (profile P Q) :=
  (free_iff_test K _ _ _).symm.trans (free_occurrence_iff K s d)

end ThreePlane.Profile
