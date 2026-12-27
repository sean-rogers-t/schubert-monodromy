module

public import ThreeGlobal.BranchArrowSignAxis
public import ThreeGlobal.BranchArrowSignLine

/-!
# The relative tangent of two packets of arbitrary ranks

At independent arrows the pair has no map from the intersection to
the exterior. Over a divisor, if both points are critical and the
second is a fold, every such map lifts to a tangent at the first.
The latter lies in a space of dimension at most one.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

namespace Branch

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {ar : ι → Arrows n E} {H T : Packet ι n E} {Y Z : Changes ι n E}

private theorem paired_derivative (D : Derivation K E E) (h : preserved ar H)
    (t : preserved ar T) :
    ∃ X : Changes ι n E, speed D ar - delta ar X ∈ constraints H ∧
      speed D ar - delta ar X ∈ constraints T ∧ ∀ v, Along D (X v) (T v) := by
  choose X hH hT _ using fun v => triple_velocity D (H v) (T v) (H v) le_rfl
  exact ⟨X,fun b _ => arrow_velocity (hH _) (hH _) (h b),
    fun b _ => arrow_velocity (hT _) (hT _) (t b), hT⟩

section Tangent
variable [CharZero K] [Fintype ι]

theorem mixed_homZero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (t : Balanced ar T) : HomZero ar ⊥ (H ⊓ T) (H ⊔ T) ⊤ := by
  apply homZero_of_solve (bot_preserved ar) (h.keep.inf t.keep) (h.keep.sup t.keep)
    (top_preserved ar) bot_le le_top (solves_mixed hi h.keep inf_le_left le_sup_left)
  simpa only [rk_bot, rk_top, sub_zero] using pair_zero hi h t

theorem mixed_zero (hi : AlgebraicIndependent K (entries ar)) (h : Balanced ar H)
    (t : Balanced ar T)
    (ty : ∀ b, deltaAt ar Y b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b))) :
    Y ∈ linearSystem (H ⊓ T) (H ⊔ T) := by
  refine fun v _ => mixed_homZero hi h t Y ?_ (fun _ _ _ => Submodule.mem_top) ty v
  intro w x hx
  rw [show x = 0 from hx, Matrix.mulVec_zero]
  exact Submodule.zero_mem _

/-- A common infinitesimal motion whose restriction to T is nonzero. -/
theorem mixed_tangent (ht : (entryIdeal K (entries ar)).height = 1)
    (h : preserved ar H) (t : Balanced ar T)
    (ch : attained ar H ≠ ⊤) (ct : attained ar T ≠ ⊤) (ft : Fold ar T) :
    ∃ X : Changes ι n E, X ∈ tangents ar H ∧ X ∈ tangents ar T ∧ X ∉ linearSystem T T := by
  obtain ⟨I,S,c⟩ := core_exists ar (attained ar T)
  have eq : attained ar H = attained ar T :=
    le_antisymm (common_image ht h t.keep ch) (common_image ht t.keep h ct)
  obtain ⟨Y,ty,obs⟩ := ft
  obtain ⟨D,hd,ne⟩ := c.moving ht t rfl ty obs
  obtain ⟨X,hx,tx,along⟩ := paired_derivative D h t.keep
  have a : speed D ar ∈ constraints H := fun b _ x _ => (c.bounds h eq).1 _ (hd b x)
  have b : speed D ar ∈ constraints T := fun b _ x _ => (c.bounds t.keep rfl).1 _ (hd b x)
  refine ⟨X,(Submodule.sub_mem_iff_right _ a).mp hx,
    (Submodule.sub_mem_iff_right _ b).mp tx, ?_⟩
  intro same
  apply ne
  intro v x hv
  simpa only [sub_add_cancel] using
    (T v).add_mem (along v x hv) (same v (Set.mem_univ _) x hv)

/-- Lift a relative motion to H by removing the motion of T. -/
theorem mixed_lift (ht : (entryIdeal K (entries ar)).height = 1)
    (h : preserved ar H) (t : Balanced ar T)
    (ch : attained ar H ≠ ⊤) (ct : attained ar T ≠ ⊤) (ft : Fold ar T)
    (ty : ∀ b, deltaAt ar Y b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b))) :
    ∃ U : Changes ι n E, U ∈ tangents ar H ∧ Y - U ∈ linearSystem (H ⊓ T) (H ⊔ T) := by
  have p (b) : deltaAt ar Y b ∈ stable (H (armSource b)) (H (armTarget b)) ⊔
      stable (T (armSource b)) (T (armTarget b)) := by
    rw [stable_sup]
    exact ty b
  choose M hm N hn eq using fun b => Submodule.mem_sup.mp (p b)
  have a : N ∈ attained ar T := (mem_attained _).mpr ⟨0,fun b => by
    simpa only [deltaAt, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, sub_zero] using hn b⟩
  obtain ⟨D,hd⟩ := speed_of_mem ht t.keep ct a
  obtain ⟨X,hx,tx,_⟩ := paired_derivative D h t.keep
  rw [← hd] at hx tx
  have nt : N ∈ constraints T := fun b _ => hn b
  have xt : X ∈ tangents ar T := (Submodule.sub_mem_iff_right _ nt).mp tx
  have yt : Y - X ∈ tangents ar H := by
    change delta ar (Y-X) ∈ constraints H
    rw [map_sub, show delta ar Y = M+N from funext fun b => (eq b).symm, add_sub_assoc]
    exact (constraints H).add_mem (fun b _ => hm b) hx
  obtain ⟨Z,hz,tz,nz⟩ := mixed_tangent ht h t ch ct ft
  obtain ⟨c,hc⟩ := scalar_tangent ht t tz nz xt
  refine ⟨Y - X + c • Z,(tangents ar H).add_mem yt ((tangents ar H).smul_mem _ hz),?_⟩
  rw [← sub_sub,sub_sub_cancel]
  exact fun v _ x hx => Submodule.mem_sup_right (hc v (Set.mem_univ _) x hx.2)

theorem mixed_line (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar H) (t : Balanced ar T)
    (ch : attained ar H ≠ ⊤) (ct : attained ar T ≠ ⊤) (ft : Fold ar T)
    (ty : ∀ b, deltaAt ar Y b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b)))
    (tz : ∀ b, deltaAt ar Z b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b)))
    (nz : Z ∉ linearSystem (H ⊓ T) (H ⊔ T)) :
    ∃ c : E, Y - c • Z ∈ linearSystem (H ⊓ T) (H ⊔ T) := by
  obtain ⟨U,tu,yu⟩ := mixed_lift ht h.keep t ch ct ft ty
  obtain ⟨V,tv,zv⟩ := mixed_lift ht h.keep t ch ct ft tz
  let W := linearSystem (H ⊓ T) (H ⊔ T)
  have le : linearSystem H H ≤ W :=
    fun X hx v _ x h => Submodule.mem_sup_left (hx v (Set.mem_univ _) x h.1)
  have nv : V ∉ linearSystem H H := fun hv => nz ((W.sub_mem_iff_left (le hv)).mp zv)
  obtain ⟨c,hc⟩ := scalar_tangent ht h tv nv tu
  refine ⟨c,?_⟩
  convert W.sub_mem (W.add_mem yu (le hc)) (W.smul_mem c zv) using 1
  rw [smul_sub]
  abel

end Tangent

/-- The rank of the induced map on the intersection, modulo the sum. -/
def relativeRank (H T : Packet ι n E) (Y : Changes ι n E) : VectorZ ι n :=
  rk ((H ⊔ T) ⊔ (fun v => ((H ⊓ T) v).map (Y v).mulVecLin)) - rk (H ⊔ T)

private theorem relative_le {c : E} (a : Y - c • Z ∈ linearSystem (H ⊓ T) (H ⊔ T)) :
    (H ⊔ T) ⊔ (fun v => ((H ⊓ T) v).map (Y v).mulVecLin) ≤
      (H ⊔ T) ⊔ (fun v => ((H ⊓ T) v).map (Z v).mulVecLin) := by
  refine sup_le le_sup_left ?_
  intro v x hx
  obtain ⟨u,hu,rfl⟩ := hx
  have e := a v (Set.mem_univ _) u hu
  rw [Pi.sub_apply,Pi.smul_apply,Matrix.sub_mulVec,Matrix.smul_mulVec] at e
  refine Submodule.mem_sup.mpr ⟨_,e,_,Submodule.smul_mem _ c ⟨u,hu,rfl⟩,?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,sub_add_cancel]

theorem mixed_rank [CharZero K] [Fintype ι] (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar H) (t : Balanced ar T)
    (ch : attained ar H ≠ ⊤) (ct : attained ar T ≠ ⊤) (ft : Fold ar T)
    (ty : ∀ b, deltaAt ar Y b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b)))
    (tz : ∀ b, deltaAt ar Z b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b)))
    (ny : Y ∉ linearSystem (H ⊓ T) (H ⊔ T)) (nz : Z ∉ linearSystem (H ⊓ T) (H ⊔ T)) :
    relativeRank H T Y = relativeRank H T Z := by
  obtain ⟨_,a⟩ := mixed_line ht h t ch ct ft ty tz nz
  obtain ⟨_,b⟩ := mixed_line ht h t ch ct ft tz ty ny
  rw [relativeRank, relativeRank, le_antisymm (relative_le a) (relative_le b)]

open ThreePlane.Frame ThreePlane.Bridge

variable {L : Type} [Field L] [Algebra K L] (l : L →ₐ[K] E)

abbrev extendPacket (H : Packet ι n L) : Packet ι n E :=
  fun v => fieldImage l (H v)

abbrev extendChanges (Y : Changes ι n L) : Changes ι n E :=
  fun v => (Y v).map l

theorem rk_extendPacket (H : Packet ι n L) : rk (extendPacket l H) = rk H :=
  funext fun v => congrArg Nat.cast (fieldImage_finrank l (H v))

theorem extendPacket_sup (H T : Packet ι n L) :
    extendPacket l (H ⊔ T) = extendPacket l H ⊔ extendPacket l T :=
  funext fun v => image_sup l (H v) (T v)

theorem extendPacket_inf (H T : Packet ι n L) :
    extendPacket l (H ⊓ T) = extendPacket l H ⊓ extendPacket l T :=
  funext fun v => image_inf l (H v) (T v)

theorem arrow_map (ar : ι → Arrows n L) (b : ArmArrow ι n) :
    matrixOf (fun i => (ar i).map l.toRingHom) b = (matrixOf ar b).map l := by
  rcases b with ⟨i,_|j⟩ <;> rfl

theorem deltaAt_map (ar : ι → Arrows n L) (Y : Changes ι n L) (b : ArmArrow ι n) :
    deltaAt (fun i => (ar i).map l.toRingHom) (extendChanges l Y) b =
      (deltaAt ar Y b).map l := by
  simp only [deltaAt,arrow_map,extendChanges,Matrix.map_sub l (map_sub l),Matrix.map_mul]

theorem preserved_extendPacket {ar : ι → Arrows n L} {H : Packet ι n L}
    (h : preserved ar H) :
    preserved (fun i => (ar i).map l.toRingHom) (extendPacket l H) := by
  intro b
  rw [arrow_map]
  exact Carries.extend (h b) l.toRingHom

theorem mixed_map {ar : ι → Arrows n L} {H T : Packet ι n L} {Y : Changes ι n L}
    (ty : ∀ b, deltaAt ar Y b ∈ stable ((H ⊓ T) (armSource b)) ((H ⊔ T) (armTarget b))) :
    ∀ b, deltaAt (fun i => (ar i).map l.toRingHom) (extendChanges l Y) b ∈
      stable ((extendPacket l H ⊓ extendPacket l T) (armSource b))
        ((extendPacket l H ⊔ extendPacket l T) (armTarget b)) := by
  intro b
  rw [deltaAt_map, ← extendPacket_inf, ← extendPacket_sup]
  exact Carries.extend (ty b) l.toRingHom

theorem fieldImage_mulVec (U : Submodule L (Fin n → L)) (P : Matrix (Fin n) (Fin n) L) :
    fieldImage l (U.map P.mulVecLin) = (fieldImage l U).map (P.map l).mulVecLin := by
  change Submodule.span E ((fun x : Fin n → L => l ∘ x) '' (P.mulVecLin '' ↑U)) =
    (Submodule.span E ((fun x : Fin n → L => l ∘ x) '' ↑U)).map _
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  have f : (fun x => l ∘ P.mulVecLin x) = (fun x => (P.map l).mulVecLin (l ∘ x)) :=
    funext fun x => funext (l.toRingHom.map_mulVec P x)
  rw [f]

theorem relativeRank_map (H T : Packet ι n L) (Y : Changes ι n L) :
    relativeRank (extendPacket l H) (extendPacket l T) (extendChanges l Y) =
      relativeRank H T Y := by
  have e : (fun v => (extendPacket l (H ⊓ T) v).map (extendChanges l Y v).mulVecLin) =
      extendPacket l (fun v => ((H ⊓ T) v).map (Y v).mulVecLin) :=
    funext fun v => (fieldImage_mulVec l ((H ⊓ T) v) (Y v)).symm
  rw [relativeRank, relativeRank, ← extendPacket_sup, ← extendPacket_inf, e,
    ← extendPacket_sup,rk_extendPacket,rk_extendPacket]

end Branch

end ThreePlane.Exchange
