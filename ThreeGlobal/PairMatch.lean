module

public import ThreeGlobal.PairArms

/-!
# The pointed framed pair functor

It is enough to compare the two central planes and the common arrows.
The marked intersection calculation forces all auxiliary subspaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Affine Schubert.Descent

variable {A B K L ι : Type} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra K A]
    [Algebra K B] [Algebra K L] [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L} {H P : Submodule L (Fin n → L)}
    {w : A →ₐ[K] L} {w' : B →ₐ[K] L} {s : Shape a n m}

structure Matches (u : PlaneLifts a m x H P w) (Z : Bases ι n A)
    (z : ChainPair (heights s) k A) : Prop where
  arrows : z.ar = arms u.y Z
  left : z.H = Grass.raw u.left
  right : z.P = Grass.raw u.right

theorem Matches.map {u : PlaneLifts a m x H P w} {Z : Bases ι n A}
    {z : ChainPair (heights s) k A} (h : Matches u Z z)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    Matches (u.map f hf) (Z.map f.toRingHom) (z.map f.toRingHom) := by
  constructor
  · change (fun i => (z.ar i).map f.toRingHom) = arms (f.toRingHom ∘ u.y) _
    rw [h.arrows, arms_map]
  · change extend _ z.H = Grass.raw (mapPlane f.toRingHom u.left)
    rw [h.left, Grass.raw_map]
    rfl
  · change extend _ z.P = Grass.raw (mapPlane f.toRingHom u.right)
    rw [h.right, Grass.raw_map]
    rfl

theorem Matches.coordinates {u v : PlaneLifts a m x H P w} {Y Z : Bases ι n A}
    {z : ChainPair (heights s) k A} (h : Matches u Y z) (h' : Matches v Z z) :
    u = v ∧ Y = Z := by
  obtain ⟨hy,hz⟩ := arms_injective (h.arrows.symm.trans h'.arrows)
  exact ⟨PlaneLifts.ext hy (Grass.raw_injective (h.left.symm.trans h'.left))
    (Grass.raw_injective (h.right.symm.trans h'.right)),hz⟩

variable (s : Shape a n m)
  (e : ExactPlane a m (cellOver L x) H) (e' : ExactPlane a m (cellOver L x) P)
  [IsLocalHom w] [IsLocalRing A]

include e e'

theorem matches_unique (u : PlaneLifts a m x H P w) (Z : Bases ι n A)
    {z z' : ChainPair (heights s) k A} (h : Matches u Z z) (h' : Matches u Z z') :
    z = z' := by
  refine ChainPair.ext_subsingleton (h.arrows.trans h'.arrows.symm)
    (h.left.trans h'.left.symm) (h.right.trans h'.right.symm) ?_ ?_
  · rw [h.arrows, h.left]
    exact arms_unique s e Z u.base (good_raw s.size u.left)
      (show extend w.toRingHom (Grass.raw u.left) = H from
        (Grass.raw_map _ _).symm.trans u.leftRed)
  · rw [h.arrows, h.right]
    exact arms_unique s e' Z u.base (good_raw s.size u.right)
      (show extend w.toRingHom (Grass.raw u.right) = P from
        (Grass.raw_map _ _).symm.trans u.rightRed)

theorem matches_exists (u : PlaneLifts a m x H P w) (Z : Bases ι n A) :
    ∃ z : ChainPair (heights s) k A, Matches u Z z := by
  have hl := good_raw s.size u.left
  have hr := good_raw s.size u.right
  have rl : extend w.toRingHom (Grass.raw u.left) = H := (Grass.raw_map _ _).symm.trans u.leftRed
  have rr : extend w.toRingHom (Grass.raw u.right) = P := (Grass.raw_map _ _).symm.trans u.rightRed
  exact ⟨⟨arms u.y Z,_,_,hl,hr,
    fun i => Classical.choice (arms_exists s e Z u.base hl rl u.leftCut i),
    fun i => Classical.choice (arms_exists s e' Z u.base hr rr u.rightCut i)⟩,⟨rfl,rfl,rfl⟩⟩

variable {u₀ : PlaneLifts a m x H P (AlgHom.id K L)}
    {Z : Bases ι n L} {z : ChainPair (heights s) k L} (h : Matches u₀ Z z)

include h

theorem matches_lift (u : PlaneLifts a m x H P w) (Y : BasisLifts Z w) :
    ∃ t : ChainLifts z w, Matches u Y.val t.val := by
  obtain ⟨t,ht⟩ := matches_exists s e e' u Y.val
  have hred := ht.map w (w' := AlgHom.id K L) rfl
  have e0 : u.map w (w' := AlgHom.id K L) rfl = u₀ := by
    apply PlaneLifts.ext
    · exact u.base.trans u₀.base.symm
    · exact Grass.raw_injective (u.leftRed.trans
        (u₀.leftRed.symm.trans (congrArg Grass.raw (mapPlane_id _))))
    · exact Grass.raw_injective (u.rightRed.trans
        (u₀.rightRed.symm.trans (congrArg Grass.raw (mapPlane_id _))))
  rw [e0,Y.property] at hred
  exact ⟨⟨t,matches_unique s e e' u₀ Z hred h⟩,ht⟩

theorem matches_preimage (t : ChainLifts z w) :
    ∃ (u : PlaneLifts a m x H P w) (Y : BasisLifts Z w), Matches u Y.val t.val := by
  have ho : ∀ i j, IsUnit (leading j ((z.ar i).comp j)).det := by
    rw [h.arrows]
    exact arms_open _ _
  let b : ι → OpenArrows n A := fun i => ⟨t.val.ar i, t.arrows_open ho i⟩
  obtain ⟨⟨y,Y⟩,hb⟩ := (allFrameEquiv ι n A).surjective b
  have ht : t.val.ar = arms y Y := funext fun i => congrArg Subtype.val (congrFun hb.symm i)
  have hr : arms (w.toRingHom ∘ y) (Y.map w.toRingHom) = arms u₀.y Z := by
    rw [arms_map, ← ht, ← h.arrows]
    exact congrArg ChainPair.ar t.property
  obtain ⟨hy,hZ⟩ := arms_injective hr
  have hy' : w ∘ y = x := hy.trans u₀.base
  have hl : extend w.toRingHom t.val.H = H := (congrArg ChainPair.H t.property).trans
    (h.left.trans ((congrArg Grass.raw (mapPlane_id _)).symm.trans u₀.leftRed))
  have hp : extend w.toRingHom t.val.P = P := (congrArg ChainPair.P t.property).trans
    (h.right.trans ((congrArg Grass.raw (mapPlane_id _)).symm.trans u₀.rightRed))
  obtain ⟨U,hU⟩ := t.val.goodH.plane s.size
  obtain ⟨V,hV⟩ := t.val.goodP.plane s.size
  refine ⟨⟨y,U,V,hy',?_,?_,?_,?_⟩,⟨Y,hZ⟩,⟨ht,hU.symm,hV.symm⟩⟩
  · rw [hU]
    apply arms_cuts s e Y hy' t.val.goodH hl
    rw [← ht]
    exact t.val.left
  · rw [hV]
    apply arms_cuts s e' Y hy' t.val.goodP hp
    rw [← ht]
    exact t.val.right
  · rw [Grass.raw_map, hU]
    exact hl
  · rw [Grass.raw_map, hV]
    exact hp

end ThreePlane.Pair
