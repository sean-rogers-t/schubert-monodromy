module

public import ThreeGlobal.ProfilePositionOrdinary

/-!
# Recovering the full code from the ordinary intersection dimensions

Along an arm the two chosen subspaces embed into the center.
Their images are the actual flag intersections at the marked steps.
Before the first mark both images vanish. Between marks inclusion and
equality of ranks keep each image constant.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair Schubert.Descent

variable {L ι : Type} [Field L] {n k m : ℕ} [Fintype ι]
    {a : ι → Fin k → ℕ} {s : Shape a n m} {z z' : ChainPair (heights s) k L}

/-- A zero initial segment followed by the most recent marked value. -/
def expandMarks (s : Shape a n m) (p : ℕ × (ι → Fin k → ℕ)) : ArmVertex ι n → ℕ
  | none => p.1
  | some (i,t) =>
    if hz : count (mark s i) t = 0 then 0
    else p.2 i ⟨count (mark s i) t - 1, by have := count_le (mark s i) t; omega⟩

private theorem code_image (z : ChainPair (heights s) k L) (i : ι)
    (ho : ∀ t, IsUnit (leading t ((z.ar i).comp t)).det) (t : Fin (n+1)) :
    code z (some (i,t)) = finrank L ↥((z.left i).image t ⊓ (z.right i).image t) := by
  let F : OpenArrows n L := ⟨z.ar i,ho⟩
  have hi : Function.Injective ((z.ar i).comp t).mulVecLin := F.comp_injective t
  unfold Chain.image
  rw [← Submodule.map_inf _ hi]
  exact (Submodule.equivMapOfInjective _ hi ((z.left i).W t ⊓ (z.right i).W t)).finrank_eq

theorem code_eq_expand (z : ChainPair (heights s) k L)
    (ho : ∀ i t, IsUnit (leading t ((z.ar i).comp t)).det) :
    code z = expandMarks s (marked z) := by
  funext v
  rcases v with _ | ⟨i,t⟩
  · rfl
  let F : OpenArrows n L := ⟨z.ar i,ho i⟩
  rw [code_image z i (ho i), expandMarks]
  split
  next hz =>
    have g : Good (count (mark s i) t) ((z.left i).image t) := (z.left i).image_good F t
    rw [hz] at g
    rw [g.zero, bot_inf_eq, finrank_bot]
  next hz =>
    let j : Fin k := ⟨count (mark s i) t - 1, by have := count_le (mark s i) t; omega⟩
    have hl := (before_count (mark_strict s i) j t).mp (by dsimp [j]; omega)
    have hd : heights s i (mark s i j) = heights s i t := by
      unfold heights
      rw [count_mark (mark_strict s i)]
      dsimp [j]
      omega
    have eq {H} (c : Chain (heights s i) F.val H) : c.image (mark s i j) = c.image t :=
      (hd ▸ c.image_good F (mark s i j) : Good (heights s i t) _).eq_of_le
        (c.image_good F t) (c.image_mono hl)
    change _ = code z (some (i,mark s i j))
    rw [code_image z i (ho i), eq (z.left i), eq (z.right i)]

variable {x : ↥(strictIndices ι n) → L} {H P H' P' : Submodule L (Fin n → L)}
    {Y Y' : Bases ι n L}

private theorem image_mark {ar : Arrows n L} {U : Submodule L (Fin n → L)} (i : ι)
    (ha : ar = arms x Y i) (g : Good k U) (hu : U = H)
    (e : ExactPlane a m (cellOver L x) H) (c : Chain (heights s i) ar U) (j : Fin k) :
    c.image (mark s i j) = H ⊓ steps (cellFrame (cellOver L x)) a m i j := by
  subst U ar
  have hc := (image_exact s g (extend_id H) (y := padded x) e i
    (allFrameEquiv ι n L (x,Y) i) (arms_range x Y i) c j).1
  rw [ker_of_row_span (rowSpans_cellRows (padded x) a m (i,j))] at hc
  exact hc

variable {K : Type} [Field K] [Algebra K L]
    {u : PlaneLifts a m x H P (AlgHom.id K L)} {u' : PlaneLifts a m x H' P' (AlgHom.id K L)}

theorem marked_eq_ordinary (e : ExactPlane a m (cellOver L x) H)
    (f : ExactPlane a m (cellOver L x) P) (h : Matches u Y z) :
    marked z = ordinary (cellFrame (cellOver L x)) a m H P := by
  have hl := h.left.trans ((congrArg Grass.raw (mapPlane_id _)).symm.trans u.leftRed)
  have hr := h.right.trans ((congrArg Grass.raw (mapPlane_id _)).symm.trans u.rightRed)
  have ha : z.ar = arms x Y := h.arrows.trans (congrArg (fun y => arms y Y) u.base)
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · change finrank L ↥(z.H ⊓ z.P) = finrank L ↥(H ⊓ P)
    rw [hl,hr]
  · have ho : ∀ t, IsUnit (leading t ((z.ar i).comp t)).det := by
      rw [ha]
      exact arms_open _ _ i
    change code z (some (i,mark s i j)) = finrank L ↥((H ⊓ P) ⊓ _)
    rw [code_image z i ho, image_mark i (congrFun ha i) z.goodH hl e,
      image_mark i (congrFun ha i) z.goodP hr f, inf_inf_inf_comm, inf_idem]

/-- The complete code, expressed directly in the original flag coordinates. -/
theorem code_eq_expand_ordinary (e : ExactPlane a m (cellOver L x) H)
    (f : ExactPlane a m (cellOver L x) P) (h : Matches u Y z) :
    code z = expandMarks s (ordinary (cellFrame (cellOver L x)) a m H P) := by
  rw [code_eq_expand z (by rw [h.arrows]; exact arms_open _ _), marked_eq_ordinary e f h]

/-- Equality of the full arm codes requires just the ordinary profile. -/
theorem code_eq_iff_ordinary (e : ExactPlane a m (cellOver L x) H)
    (f : ExactPlane a m (cellOver L x) P) (e' : ExactPlane a m (cellOver L x) H')
    (f' : ExactPlane a m (cellOver L x) P') (h : Matches u Y z) (h' : Matches u' Y' z') :
    code z = code z' ↔ ordinary (cellFrame (cellOver L x)) a m H P =
      ordinary (cellFrame (cellOver L x)) a m H' P' := by
  constructor
  · intro he
    rw [← marked_eq_ordinary e f h, ← marked_eq_ordinary e' f' h']
    unfold marked
    rw [he]
  · intro he
    rw [code_eq_expand_ordinary e f h, code_eq_expand_ordinary e' f' h', he]

end ThreePlane.Profile
