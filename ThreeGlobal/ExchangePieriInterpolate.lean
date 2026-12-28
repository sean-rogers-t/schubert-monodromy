module

public import ThreeGlobal.ExchangePieriPacking
public import ThreeGlobal.TilePositive

/-!
# Simultaneous first-order interpolation on the two pivot columns

One pivot of flag i has direction (1,zᵢ) and the other (0,1).
Different labels have distinct slopes. On a folded row it suffices
to interpolate a linear polynomial at at most two distinct slopes.
An unfolded rectangular row sees only one label and both pivots.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Packing

open ThreePlane.Frame ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} (p : Packing s) (z : ι → K)

def seed (i : ι) : Mat (R K ι n) n :=
  perm _ (p.order i) * transvection (last s i) (first s i) (C (z i))

theorem seed_unit (i : ι) : IsUnit (origin (p.seed z i)) := by
  rw [seed,origin_mul,origin_perm]
  refine (unit_perm _).mul ?_
  rw [Matrix.isUnit_iff_isUnit_det]
  change IsUnit (constantCoeff.mapMatrix _).det
  rw [← RingHom.map_det, det_transvection_of_ne _ _ (first_lt_last s i).ne', map_one]
  exact isUnit_one

theorem seed_jet (t : Coord ι n) (i : ι) : jet t (p.seed z i) = 0 := by
  rw [seed,jet_mul,jet_perm,Matrix.zero_mul,zero_add,transvection,jet_add,jet_one,zero_add]
  have he : jet t (Matrix.single (last s i) (first s i) (C (z i))) = 0 := by
    ext r c
    simp [jet, Matrix.single_apply,apply_ite (pderiv t)]
  rw [he,Matrix.mul_zero]

theorem pivots (i : ι) (c : Fin n) :
    (p.order i c).val < 2 ↔ c = first s i ∨ c = last s i := by
  constructor
  · intro h
    rcases (show (p.order i c).val = 0 ∨ (p.order i c).val = 1 by omega) with e|e
    · exact .inl ((p.order i).injective (Fin.ext (e.trans (p.low i).symm)))
    exact .inr ((p.order i).injective (Fin.ext (e.trans (p.high i).symm)))
  rintro (rfl|rfl)
  · rw [p.low]; decide
  rw [p.high]; decide

theorem marks (i : ι) (c : Fin n) (j : Fin 2)
    (h : c.val + 1 = (ThreePlane.Pair.mark s i j).val) : (p.order i c).val < 2 := by
  apply (p.pivots i c).mpr
  have := s.bound i j
  change c.val + 1 = prescribedPivots m (a i) j at h
  rcases (show j = 0 ∨ j = 1 by omega) with e|e <;> subst j
  · left
    apply Fin.ext
    dsimp [first,prescribedPivots] at h ⊢
    omega
  right
  apply Fin.ext
  dsimp [last,prescribedPivots] at h ⊢
  omega

theorem seed_low (i : ι) (r c : Fin n) (hr : 2 ≤ r.val) (hc : (p.order i c).val < 2) :
    p.seed z i r c = 0 := by
  have e : r ≠ p.order i c := by omega
  rw [seed]
  by_cases cp : c = first s i
  · subst c
    have b : r ≠ p.order i (last s i) := by have := p.high i; omega
    rw [mul_transvection_apply_same]
    simp [perm,e,b]
  rw [mul_transvection_apply_of_ne _ _ _ _ cp]
  simp [perm,e]

structure Interpolation where
  move : Mat (R K ι n) n
  zero : origin move = 0
  exact : ∀ i (r c : Fin n), 2 ≤ r.val → (p.order i c).val < 2 →
    c < (p.order i).symm r → (move * p.seed z i) r c = input K i r c

private theorem row (hinj : Function.Injective z) (r : Fin n) :
    ∃ u v : R K ι n, constantCoeff u = 0 ∧ constantCoeff v = 0 ∧
      (∀ i, 2 ≤ r.val → first s i < (p.order i).symm r →
        u + C (z i)*v = input K i r (first s i)) ∧
      (∀ i, 2 ≤ r.val → last s i < (p.order i).symm r →
        v = input K i r (last s i)) := by
  by_cases hr : 2 ≤ r.val
  swap
  · exact ⟨0,0,map_zero _,map_zero _,fun _ h => (hr h).elim,fun _ h => (hr h).elim⟩
  let f := fun i => input K i r (first s i)
  let g := fun i => input K i r (last s i)
  by_cases both : ∃ i, last s i < (p.order i).symm r
  · obtain ⟨i,hi⟩ := both
    refine ⟨f i - C (z i) * g i, g i, by simp [f,g,input],by simp [g,input],?_,?_⟩
    · intro j _ hj
      have := p.single r hr i j hi hj
      subst j
      exact sub_add_cancel ..
    intro j _ hj
    rw [← p.single r hr i j hi (lt_trans (first_lt_last s j) hj)]
  have no (i : ι) (h : last s i < (p.order i).symm r) : False := both ⟨i,h⟩
  by_cases any : ∃ i, first s i < (p.order i).symm r
  swap
  · exact ⟨0,0,map_zero _, map_zero _,fun i _ h => (any ⟨i,h⟩).elim,
      fun i _ h => (no i h).elim⟩
  obtain ⟨i,hi⟩ := any
  by_cases two : ∃ j, i ≠ j ∧ first s j < (p.order j).symm r
  swap
  · refine ⟨f i,0,by simp [f,input],map_zero _,fun j _ hj => ?_,fun u _ h => (no u h).elim⟩
    have eq : i = j := by_contra fun h => two ⟨j,h,hj⟩
    rw [mul_zero,add_zero,← eq]
  obtain ⟨j,ij,hj⟩ := two
  let v : R K ι n := C ((z j - z i)⁻¹) * (f j - f i)
  have vh : constantCoeff v = 0 := by simp [v,f,input]
  have eq : (C (z j) - C (z i)) * v = f j - f i := by
    have ne : z j - z i ≠ 0 := sub_ne_zero.mpr (hinj.ne ij.symm)
    unfold v
    rw [← map_sub,← mul_assoc,← map_mul,mul_inv_cancel₀ ne,map_one,one_mul]
  refine ⟨f i - C (z i) * v,v,by simp [f,input,vh],vh,fun l _ hl => ?_,
    fun u _ h => (no u h).elim⟩
  rcases (p.pair r hr i j l hi hj hl).resolve_left ij with ei|ej
  · subst l
    exact sub_add_cancel ..
  subst l
  change f i - C (z i) * v + C (z j) * v = f j
  rw [sub_mul] at eq
  calc
    _ = f i + (C (z j) * v - C (z i) * v) := by abel
    _ = f j := by rw [eq,add_sub_cancel]

theorem interpolate (hinj : Function.Injective z) : Nonempty (p.Interpolation z) := by
  choose u v hu hv firstRow lastRow using row p z hinj
  let M : Mat (R K ι n) n := Matrix.of fun r c => if c.val = 0 then u r else v r
  refine ⟨M,?_,fun i r c hr hc h => ?_⟩
  · ext r c
    simp [M,origin,apply_ite constantCoeff,hu,hv]
  rw [seed,← Matrix.mul_assoc]
  rcases (p.pivots i c).mp hc with e | e <;> subst c
  · rw [mul_transvection_apply_same,mul_perm,mul_perm]
    simpa [M,p.low,p.high] using firstRow r i hr h
  rw [mul_transvection_apply_of_ne _ _ _ _ (first_lt_last s i).ne',mul_perm]
  simpa [M,p.high] using lastRow r i hr h

end ThreePlane.Compute.Pieri.Packing
