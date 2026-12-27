module

public import ThreeGlobal.BranchArrowSignSplit

/-!
# Lifting the secant to mixed order on the rank changing locus

The pivot chart is a linear system in its residual variables. A nonzero
residual at both endpoints and a one-dimensional kernel at the common
reduction give a lift of the secant to second order.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

variable {d : Diagram}

theorem normal_free_map (p : Pairs d R) {A : Type} [CommRing A] (f : R →+* A) :
    (p.map f).normal.freeEntry = f ∘ p.normal.freeEntry := by
  rw [← show (p.normal.map f) = (p.map f).normal from (normalEquiv_map f p).symm]
  exact Normal.freeEntry_map _ _

theorem normal_z_map (p : Pairs d R) {A : Type} [CommRing A] (f : R →+* A) :
    (p.map f).normal.zEntry = f ∘ p.normal.zEntry := by
  rw [← show (p.normal.map f) = (p.map f).normal from (normalEquiv_map f p).symm]
  exact Normal.zEntry_map _ _

theorem pair_eq_of_entries (p q : Pairs d R)
    (h : p.normal.freeEntry = q.normal.freeEntry)
    (k : p.normal.zEntry = q.normal.zEntry) : p = q :=
  (normalEquiv d R).injective (Normal.entry_ext h k)

theorem pivot_unit {A : Type} [CommRing A] (f : A →+* E) [IsLocalHom f]
    (u : FreeIndex d → A) (p : Pairs d E) (he : f ∘ u = p.normal.freeEntry) :
    ∀ v, IsUnit (pivotBlock u v) := by
  intro v
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff f, RingHom.map_det]
  change IsUnit (pivotBlock (f ∘ u) v).det
  rw [he, ← Matrix.isUnit_iff_isUnit_det]
  exact p.normal.free.property _

theorem fst_local (E : Type) [Field E] : IsLocalHom (fstHom E E E).toRingHom := by
  constructor
  intro a ha
  exact isUnit_iff_isUnit_fst.mpr ha

theorem residual_dual (p : Pairs d (Dual E))
    (hz : fst ∘ p.normal.zEntry = 0) :
    residual (fst ∘ p.normal.freeEntry) (snd ∘ p.normal.zEntry) = 0 := by
  apply (residual_zero_iff _ _).mpr
  intro a
  have e := congrArg (fun M => Matrix.map M snd) (p.normal.relation a)
  have eq (v) : (p.normal.coord v).Z.map fst = 0 :=
    Matrix.ext fun i j => congrFun hz ⟨v,i,j⟩
  rw [change_mul, change_mul, eq, eq, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e
  exact e

theorem dual_variation (p : Pairs d E) (hz : p.normal.zEntry = 0)
    (z : ZIndex d → E) (h : residual p.normal.freeEntry z = 0) :
    ∃ q : Pairs d (Dual E), q.map (fstHom E E E).toRingHom = p ∧
      snd ∘ q.normal.zEntry = z := by
  let f := (fstHom E E E).toRingHom
  have : IsLocalHom f := fst_local _
  let u := (inlHom E E) ∘ p.normal.freeEntry
  let w : ZIndex d → Dual E := fun i => ⟨0,z i⟩
  have e : residual u w = 0 := by
    let y := (inlHom E E) ∘ z
    have hy : residual u y = 0 := by
      funext i
      refine (residual_map (inlHom E E) _ _ i).symm.trans ?_
      rw [h, Pi.zero_apply, map_zero]
      rfl
    have he : w = (TrivSqZeroExt.inr (1:E) : Dual E) • y := by
      funext i
      apply TrivSqZeroExt.ext
      · exact (zero_mul _).symm
      change z i = (0:E)*0 + 1*z i
      rw [zero_mul,one_mul,zero_add]
    rw [he, map_smul, hy, smul_zero]
  let q := fromEntries ⟨u,pivot_unit f u p rfl⟩ w e
  refine ⟨q.pairs, pair_eq_of_entries _ _ ?_ ?_, ?_⟩
  · rw [normal_free_map, Normal.normal_pairs, show q = _ from rfl, fromEntries_free]
    rfl
  · rw [normal_z_map, Normal.normal_pairs,hz]
    rfl
  rw [Normal.normal_pairs]
  rfl

theorem jet_residual (u : FreeIndex d → Dual E) (y : ZIndex d → Dual E)
    (hy : residual u y = 0) : residual (jetFree ∘ u) (jetKer ∘ y) = 0 := by
  apply (residual_zero_iff _ _).mpr
  intro a
  let c := arrowBlocks u a
  change c.C.map jetFree * (zBlock y (d.s a)).map jetKer =
    (zBlock y (d.t a)).map jetKer * c.K.map jetFree
  rw [(jet_mul_mat _ _).1, (jet_mul_mat _ _).2]
  exact congrArg (fun M => Matrix.map M jetKer) ((residual_zero_iff _ _).mp hy a)

theorem jet_units (K : Type) [Field K] [Algebra K E] (p : Pairs d (Dual E)) :
    ∀ v, IsUnit (pivotBlock (jetFree ∘ p.normal.freeEntry) v) := by
  let f := ((base K E).comp (side K E)).toRingHom
  have : IsLocalHom f := ⟨fun _ h => isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_isUnit_fst.mpr h)⟩
  refine pivot_unit f (jetFree ∘ p.normal.freeEntry) (p.map (base K E).toRingHom) ?_
  rw [normal_free_map]
  rfl

theorem pair_from {A B : Type} [CommRing A] [CommRing B]
    (u : Free d A) (w : ZIndex d → A) (e : residual u.val w = 0)
    (p : Pairs d B) (b : A →+* B)
    (a : b ∘ u.val = p.normal.freeEntry) (h : b ∘ w = p.normal.zEntry) :
    (fromEntries u w e).pairs.map b = p := by
  apply pair_eq_of_entries
  · rw [normal_free_map, Normal.normal_pairs, fromEntries_free]
    exact a
  rw [normal_z_map, Normal.normal_pairs]
  exact h

theorem pair_double (K : Type) [Field K] [Algebra K E]
    (p : Pairs d (Dual E)) (hz : fst ∘ p.normal.zEntry = 0)
    (y : ZIndex d → Dual E) (hy : residual p.normal.freeEntry y = 0)
    (eq : fst ∘ y = snd ∘ p.normal.zEntry) :
    ∃ q : Pairs d (Mixed E), q.map (side K E).toRingHom = p ∧
      q.map (other K E).toRingHom = p := by
  let u := jetFree ∘ p.normal.freeEntry
  let w := jetKer ∘ y
  have hu := jet_units K p
  have e := jet_residual _ _ hy
  have b (i) : (⟨0,(y i).fst⟩ : Dual E) = p.normal.zEntry i :=
    TrivSqZeroExt.ext (congrFun hz i).symm (congrFun eq i)
  let u' : Free d (Mixed E) := ⟨u,hu⟩
  refine ⟨(fromEntries u' w e).pairs, pair_from u' w e p (side K E).toRingHom ?_ ?_,
    pair_from u' w e p (other K E).toRingHom ?_ ?_⟩
  · rfl
  · exact funext b
  · rfl
  exact funext b

theorem pair_secant [Fintype d.V] [Fintype d.A] (p : Pairs d R) (φ : R →ₐ[K] Dual E)
    [IsLocalHom ((base K E).comp φ)] (f g : R →ₐ[K] L)
    (joint : ∀ x y, f x = f y → g x = g y → x = y)
    (hf : f ∘ p.normal.zEntry ≠ 0) (hg : g ∘ p.normal.zEntry ≠ 0)
    (hz : fst ∘ (p.map φ.toRingHom).normal.zEntry = 0)
    (line : ∀ v : Pairs d (Dual E),
      v.map (base K E).toRingHom = (p.map φ.toRingHom).map (base K E).toRingHom →
      ∃ c : E, snd ∘ v.normal.zEntry = c • (snd ∘ (p.map φ.toRingHom).normal.zEntry)) :
    ∃ q : Pairs d (Mixed E), q.map (side K E).toRingHom = p.map φ.toRingHom ∧
      q.map (other K E).toRingHom = p.map φ.toRingHom := by
  let t := p.map φ.toRingHom
  let u := t.map (base K E).toRingHom
  have e : u.normal.freeEntry = ((base K E).comp φ) ∘ p.normal.freeEntry := by
    rw [show u = _ from rfl, normal_free_map, show t = _ from rfl, normal_free_map]
    rfl
  have z : u.normal.zEntry = 0 := by rw [show u = _ from rfl, normal_z_map]; exact hz
  have h : residual (((base K E).comp φ) ∘ p.normal.freeEntry) (snd ∘ t.normal.zEntry) = 0 := by
    rw [← e, show u = _ from rfl, normal_free_map]
    exact residual_dual t hz
  obtain ⟨y,hy,eq⟩ := residual_lift p φ f g joint hf hg _ h (by
    intro w hw
    rw [← e] at hw
    obtain ⟨a,ha,hw⟩ := dual_variation u z w hw
    rw [← hw]
    exact line a ha)
  refine pair_double K t hz y ?_ eq
  rw [show t = _ from rfl, normal_free_map]
  exact hy

end Branch

end ThreePlane.Exchange
