module

public import ThreeGlobal.ExchangePieriInterpolate

/-!
# Realizing the interpolation by independent frames

The shared linear motion acts on the left. The remaining entries
are supplied by arbitrary local variations outside the pivot block
and upper triangular column operations inside it. The first jet is
the identity on all frame entries. Thus the solution persists for
independent flags by algebraic independence.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri.Packing.Interpolation

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Profile.Tile Matrix MvPolynomial

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    {s : Shape a n m} {p : Packing s} {z : ι → K} (v : p.Interpolation z)

def rest (i : ι) : Mat (R K ι n) n :=
  input K i - v.move * p.seed z i

def adjust (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun r c => if 2 ≤ r.val ∧ (p.order i c).val < 2 then 0 else v.rest i r c

def change (i : ι) : Mat (R K ι n) n :=
  Matrix.of fun q c => if 2 ≤ (p.order i q).val ∧ (p.order i c).val < 2
    then v.rest i (p.order i q) c else 0

def middle (i : ι) := p.seed z i + v.adjust i
def right (i : ι) := 1 + v.change i
def frames (i : ι) := (1 + v.move) * v.middle i * v.right i

theorem change_seed (i : ι) : p.seed z i * v.change i = perm _ (p.order i) * v.change i := by
  rw [seed,Matrix.mul_assoc]
  congr 1
  ext r c
  by_cases e : r = last s i
  · subst r
    rw [transvection_mul_apply_same]
    simp [change,p.low]
  rw [transvection_mul_apply_of_ne _ _ _ _ e]

theorem parts (i : ι) : v.move * p.seed z i + v.adjust i + p.seed z i * v.change i = input K i := by
  ext r c
  rw [change_seed, Matrix.add_apply, Matrix.add_apply,perm_mul]
  simp only [adjust,change,Matrix.of_apply,Equiv.apply_symm_apply,rest,Matrix.sub_apply]
  split <;> simp only [add_zero,add_sub_cancel]

theorem rest_zero (i : ι) (r c : Fin n) : constantCoeff (v.rest i r c) = 0 := by
  have eq := congrArg (fun M : Mat K n => M r c)
    (show origin (v.move * p.seed z i) = 0 by rw [origin_mul,v.zero,Matrix.zero_mul])
  change constantCoeff ((v.move * p.seed z i) r c) = 0 at eq
  simp [rest,eq,input]

theorem adjust_zero (i : ι) : origin (v.adjust i) = 0 := by
  ext r c
  simp [origin,adjust,apply_ite constantCoeff,v.rest_zero]

theorem change_zero (i : ι) : origin (v.change i) = 0 := by
  ext r c
  simp [origin,change,apply_ite constantCoeff,v.rest_zero]

theorem frames_zero (i : ι) : origin (v.frames i) = origin (p.seed z i) := by
  simp only [frames,middle,right,origin_mul,origin_add,origin_one,v.zero,
    adjust_zero,change_zero,add_zero,Matrix.one_mul,Matrix.mul_one]

theorem frames_jet (t : Coord ι n) (i : ι) : jet t (v.frames i) = jet t (input K i) := by
  rw [← v.parts i]
  simp only [frames,middle,right,jet_mul,jet_add,jet_one,seed_jet,origin_mul,
    origin_add,origin_one,v.zero,adjust_zero,change_zero,
    add_zero,zero_add,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one]

theorem upper (i : ι) (r c : Fin n) (h : c < r) :
    v.right i r c = 0 := by
  rw [right,Matrix.add_apply,Matrix.one_apply,ite_eq_right h.ne',zero_add,
    change,Matrix.of_apply]
  split
  next b =>
    rw [rest,Matrix.sub_apply,v.exact i _ _ b.1 b.2 (by rwa [Equiv.symm_apply_apply])]
    exact sub_self _
  rfl

theorem pivot (i : ι) (c : Fin n)
    (h : ∃ j, c.val + 1 = (ThreePlane.Pair.mark s i j).val)
    (r : Fin n) (hr : 2 ≤ r.val) : v.middle i r c = 0 := by
  obtain ⟨j,hj⟩ := h
  have hc := p.marks i c j hj
  rw [middle,Matrix.add_apply,p.seed_low z i r c hr hc,zero_add]
  rw [adjust,Matrix.of_apply,ite_eq_left ⟨hr,hc⟩]

private theorem frame {L : Type} [Field L] (M : Mat L n) (h : IsUnit M) :
    ∃ f : Frame L (Fin n), ∀ c, f c = M.col c := by
  have li := Matrix.linearIndependent_col_iff_isUnit.mpr h
  have span : ⊤ ≤ Submodule.span L (Set.range M.col) := by
    rw [← Matrix.range_mulVecLin, top_le_iff, LinearMap.range_eq_top,
      ← LinearMap.injective_iff_surjective]
    exact Matrix.mulVec_injective_of_isUnit h
  exact ⟨Module.Basis.mk li span, Module.Basis.mk_apply li span⟩

omit [Fintype ι] in
private theorem invertible {L : Type} [Field L] (M : Mat (R K ι n) n)
    (h : IsUnit (origin M)) (f : R K ι n →+* L) (hi : Function.Injective f) :
    IsUnit (M.map f) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det,map_ne_zero_iff f hi]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h
  change (constantCoeff.mapMatrix M).det ≠ 0 at h
  rw [← RingHom.map_det] at h
  exact fun eq => h (by rw [eq,map_zero])

include v in
theorem positive [CharZero K] : ∃ H, Solution (geometricCell K ι n) a m H := by
  let L := FractionRing (R K ι n)
  let f := IsScalarTower.toAlgHom K (R K ι n) L
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have u (i) : IsUnit ((v.frames i).map f.toRingHom) := by
    apply invertible _ _ _ hi
    rw [v.frames_zero]
    exact p.seed_unit z i
  choose g hg using fun i => frame _ (u i)
  have indep : AlgebraicIndependent K (flagEntries g) := by
    have e : flagEntries g = f ∘ outputs v.frames := by
      funext t
      rw [flagEntries,hg]
      rfl
    rw [e]
    exact (independent_of_jet v.frames_jet).map' hi
  apply geometric_of_independent_frames s indep
  have gu : IsUnit ((1 + v.move).map f.toRingHom) := by
    apply invertible _ _ _ hi
    rw [origin_add,origin_one,v.zero,add_zero]
    exact isUnit_one
  apply exists_solution s gu (A := fun i => (v.middle i).map f.toRingHom)
    (B := fun i => (v.right i).map f.toRingHom)
  · intro i r c h
    rw [Matrix.map_apply,v.upper i r c h,map_zero]
  · intro i c h r hr
    rw [Matrix.map_apply,v.pivot i c h r hr,map_zero]
  intro i j
  rw [hg,frames,Matrix.map_mul,Matrix.map_mul]

end ThreePlane.Compute.Pieri.Packing.Interpolation
