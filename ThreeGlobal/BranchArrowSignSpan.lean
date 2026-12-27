module

public import ThreeGlobal.BranchArrowOrbit
import Schubert.PenSimpleGeneric

/-!
# The mixed differential in ambient coordinates

Two generic packets are presented as graphs with a common vertical
complement. The mixed arrows replace the restriction on the first packet
by the restriction on the second. For these arrows, arbitrary motions
factor through the graph difference modulo attainable perturbations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar a : ι → Arrows n L} {H P : Packet ι n L} {C F : Changes ι n L}

structure Twin (ar a : ι → Arrows n L) (H P : Packet ι n L)
    (C F : Changes ι n L) : Prop where
  left : preserved ar H
  right : preserved ar P
  mixed : preserved a H
  lc : ∀ v x, C v *ᵥ x ∈ H v
  lf : ∀ v x, F v *ᵥ x ∈ P v
  fc : ∀ v x, x ∈ H v → C v *ᵥ x = x
  ff : ∀ v x, x ∈ P v → F v *ᵥ x = x
  cf : ∀ v x, C v *ᵥ (F v *ᵥ x) = C v *ᵥ x
  fC : ∀ v x, F v *ᵥ (C v *ᵥ x) = F v *ᵥ x
  ambient : ∀ b x, matrixOf a b *ᵥ x - matrixOf ar b *ᵥ x ∈ H (armTarget b)
  identify : ∀ b x, x ∈ H (armSource b) →
    F (armTarget b) *ᵥ (matrixOf a b *ᵥ x) = matrixOf ar b *ᵥ (F (armSource b) *ᵥ x)

theorem inner_inverse (D : Matrix (Fin n) (Fin n) L) :
    ∃ E : Matrix (Fin n) (Fin n) L, ∀ x, D *ᵥ (E *ᵥ (D *ᵥ x)) = D *ᵥ x := by
  let f := D.mulVecLin
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  refine ⟨(g.comp p).toMatrix', ?_⟩
  intro x
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  have ep : p (D *ᵥ x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  rw [ep]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

namespace Twin

variable (h : Twin ar a H P C F)
include h

theorem common (b) (x) (hx : x ∈ (H ⊓ P) (armSource b)) :
    matrixOf a b *ᵥ x = matrixOf ar b *ᵥ x := by
  have e := congrArg ((C (armTarget b)).mulVec) (h.identify b x hx.1)
  rwa [h.cf, h.fc _ _ (h.mixed b _ hx.1), h.ff _ _ hx.2, h.fc _ _ (h.left b _ hx.1)] at e

theorem tangent (b) :
    deltaAt a (F-C) b ∈ stable (H (armSource b)) (H (armTarget b)) := by
  intro x hx
  simp only [deltaAt, Pi.sub_apply, Matrix.sub_mulVec, ← mulVec_mulVec, Matrix.mulVec_sub,
    h.identify b x hx]
  have u := (H (armTarget b)).sub_mem (h.mixed b _ (h.lc _ x))
    ((H (armTarget b)).add_mem (h.lc _ (matrixOf a b *ᵥ x))
      (h.ambient b (F (armSource b) *ᵥ x)))
  convert u using 1
  abel

theorem factor (N : Motions ι n L)
    (hi : ∀ b, N b ∈ stable ((H ⊓ P) (armSource b)) (H (armTarget b)))
    (hs : ∀ b, N b ∈ stable (H (armSource b)) ((H ⊔ P) (armTarget b))) :
    ∃ Z : Motions ι n L, ∀ b, N b - (F-C) (armTarget b) * Z b * (F-C) (armSource b) ∈
      stable (H (armSource b)) (H (armTarget b)) := by
  let D := F-C
  choose G hg using fun v => inner_inverse (D v)
  refine ⟨fun b => G (armTarget b) * (1-C (armTarget b)) * N b *
    C (armSource b) * G (armSource b), ?_⟩
  have cut (v) (x) (hx : x ∈ H v) : x - C v *ᵥ (G v *ᵥ (D v *ᵥ x)) ∈ (H ⊓ P) v := by
    refine ⟨(H _).sub_mem hx (h.lc _ _), ?_⟩
    let y := G v *ᵥ (D v *ᵥ x)
    have e : F v *ᵥ y - C v *ᵥ y = F v *ᵥ x - x := by
      have t := hg v x
      change (F v - C v) *ᵥ y = (F v - C v) *ᵥ x at t
      rwa [Matrix.sub_mulVec, Matrix.sub_mulVec, h.fc _ _ hx] at t
    change x - C v *ᵥ y ∈ P v
    rw [(sub_eq_sub_iff_sub_eq_sub.mpr e.symm).symm]
    exact (P _).sub_mem (h.lf v x) (h.lf v y)
  have lift (v) (x) (hx : x ∈ (H ⊔ P) v) :
      x - D v *ᵥ (G v *ᵥ ((1-C v) *ᵥ x)) ∈ H v := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    have e : (1-C v) *ᵥ (y+z) = D v *ᵥ z := by
      simp only [Matrix.sub_mulVec, one_mulVec, Matrix.mulVec_add, h.fc _ _ hy, D,
        Pi.sub_apply, h.ff _ _ hz]
      abel
    rw [e,hg]
    change y+z-(F v-C v) *ᵥ z ∈ _
    rw [Matrix.sub_mulVec, h.ff _ _ hz]
    convert (H v).add_mem hy (h.lc _ z) using 1
    abel
  intro b x hx
  let y := C (armSource b) *ᵥ (G (armSource b) *ᵥ (D (armSource b) *ᵥ x))
  have eq := (H (armTarget b)).add_mem (hi b _ (cut _ _ hx))
    (lift _ _ (hs b y (h.lc _ _)))
  rw [Matrix.mulVec_sub, sub_add_sub_cancel] at eq
  simp only [Matrix.sub_mulVec (N b), ← mulVec_mulVec]
  exact eq

variable [CharZero K] [Fintype ι]

theorem span (free : AlgebraicIndependent K (entries ar))
    (eh : Balanced ar H) (ep : Balanced ar P)
    (ha : ∀ Z : Motions ι n L, (fun b => (F-C) (armTarget b) * Z b * (F-C) (armSource b))
      ∈ attained a H) : attained a H = ⊤ := by
  have hz : HomZero ar ⊥ (H ⊓ P) (H ⊔ P) ⊤ := by
    apply homZero_of_solve (bot_preserved ar) (h.left.inf h.right) (h.left.sup h.right)
      (top_preserved ar) bot_le le_top (solves_mixed free h.left inf_le_left le_sup_left)
    rw [rk_bot, rk_top, sub_zero, pair_zero free eh ep]
  apply eq_top_iff.mpr
  intro N _
  obtain ⟨X, hx⟩ := pair_motion free h.left h.left N
  let M := N - delta a X
  have hi (b) : M b ∈ stable ((H ⊓ P) (armSource b)) (H (armTarget b)) := by
    intro x hx'
    have u := (H (armTarget b)).add_mem ((hx b).1 x hx'.1)
      (h.ambient b (X (armSource b) *ᵥ x))
    change (N b - deltaAt a X b) *ᵥ x ∈ H _
    simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, h.common b x hx'] at u ⊢
    convert u using 1
    abel
  let M' : Motions ι n L := fun b => M b * C (armSource b)
  obtain ⟨Y, hy⟩ := pair_motion free h.right h.right M'
  have ys : ∀ v, Y v ∈ stable ((H ⊓ P) v) ((H ⊔ P) v) := by
    apply hz Y _ (fun _ _ _ => Submodule.mem_top)
    · intro b x hx'
      have u := ((H ⊔ P) (armTarget b)).sub_mem
        (Submodule.mem_sup_left (hi b x hx')) (Submodule.mem_sup_right ((hy b).1 x hx'.2))
      rwa [Matrix.sub_mulVec, show M' b *ᵥ x = M b *ᵥ x by
        rw [show M' b = _ from rfl, ← mulVec_mulVec, h.fc _ _ hx'.1], sub_sub_cancel] at u
    intro v x hx'
    change x = 0 at hx'
    rw [hx', Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  have split (v) : Y v ∈ stable ((H ⊓ P) v) (H v) ⊔ stable ⊤ ((H ⊔ P) v) := by
    rw [stable_sup, inf_top_eq, Pi.sup_apply, sup_left_idem]
    exact ys v
  choose U hu V hv he using fun v => Submodule.mem_sup.mp (split v)
  let W : Changes ι n L := fun v => U v * F v
  let R := M - delta a W
  have ri (b) : R b ∈ stable ((H ⊓ P) (armSource b)) (H (armTarget b)) := by
    intro x hx'
    change (M b - deltaAt a W b) *ᵥ x ∈ H _
    simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, W, h.identify b x hx'.1, h.ff _ _ hx'.2]
    exact (H _).sub_mem (hi b x hx') ((H _).sub_mem (hu _ _ ((h.left.inf h.right) b _ hx'))
      (h.mixed b _ (hu _ _ hx')))
  have rs (b) : R b ∈ stable (H (armSource b)) ((H ⊔ P) (armTarget b)) := by
    intro x hx'
    let z := F (armSource b) *ᵥ x
    have u := ((H ⊔ P) (armTarget b)).add_mem
      (Submodule.mem_sup_right ((hy b).1 z (h.lf _ _)))
      (hv (armTarget b) (matrixOf ar b *ᵥ z) Submodule.mem_top)
    have t := ((H ⊔ P) (armTarget b)).sub_mem
      (Submodule.mem_sup_left (h.ambient b (U (armSource b) *ᵥ z)))
      ((h.left.sup h.right) b _ (hv _ z Submodule.mem_top))
    have em : M' b *ᵥ z = M b *ᵥ x := by
      rw [show M' b = _ from rfl, ← mulVec_mulVec, show z = _ from rfl, h.cf, h.fc _ _ hx']
    change (M b - deltaAt a W b) *ᵥ x ∈ (H ⊔ P) _
    simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, W, h.identify b x hx',
      em, ← he, Matrix.add_mulVec, Matrix.mulVec_add, show F (armSource b) *ᵥ x = z from rfl]
      at u ⊢
    convert ((H ⊔ P) (armTarget b)).add_mem u t using 1
    abel
  obtain ⟨Z, hz⟩ := h.factor R ri rs
  have hr : R ∈ attained a H := by
    have v := (ha Z)
    obtain ⟨G, hg⟩ := (mem_attained _).mp v
    refine (mem_attained _).mpr ⟨G, fun b => ?_⟩
    have e := Submodule.add_mem _ (hz b) (hg b)
    rwa [sub_add_sub_cancel] at e
  have hd (D : Changes ι n L) : delta a D ∈ attained a H :=
    (mem_attained _).mpr ⟨D, fun b => by
      change deltaAt a D b - deltaAt a D b ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _⟩
  simpa only [R, M, sub_add_cancel] using
    (attained a H).add_mem ((attained a H).add_mem hr (hd W)) (hd X)

end Twin

end Branch

end ThreePlane.Exchange
