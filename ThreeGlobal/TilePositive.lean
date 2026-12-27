module

public import ThreeGlobal.TileGeneric
public import ThreeGlobal.TilePacking
public import ThreeGlobal.TileSolution

/-!
# A sufficient positivity test for Schubert problems

Give a permutation of the coordinate axes for each flag, with the
prescribed pivot columns in the first k axes. If their rectangular
normal positions do not overlap, the generic problem is nonempty.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Tile

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Bridge ThreePlane.Cover
open Matrix Module MvPolynomial

variable {K ι L : Type} [Field K] [Field L] {n k m : ℕ} {a : ι → Fin k → ℕ}

private theorem frame_of_unit (M : Mat L n) (hM : IsUnit M) :
    ∃ g : Frame L (Fin n), ∀ j, g j = M.col j := by
  have h₁ : LinearIndependent L M.col := Matrix.linearIndependent_col_iff_isUnit.mpr hM
  have h₂ : ⊤ ≤ Submodule.span L (Set.range M.col) := by
    rw [← Matrix.range_mulVecLin, top_le_iff, LinearMap.range_eq_top,
      ← LinearMap.injective_iff_surjective]
    exact Matrix.mulVec_injective_of_isUnit hM
  exact ⟨Module.Basis.mk h₁ h₂, Module.Basis.mk_apply h₁ h₂⟩

private theorem unit_of_origin (M : Mat (R K ι n) n) (h : IsUnit (origin M))
    (f : R K ι n →+* L) (hf : Function.Injective f) : IsUnit (M.map f) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det, map_ne_zero_iff f hf]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  change (constantCoeff.mapMatrix M).det ≠ 0 at h
  rw [← RingHom.map_det] at h
  exact fun he => h (by rw [he,map_zero])

/-- A rectangular packing implies positivity over any characteristic-zero
constant field. All inputs are finite data in the partition rectangle. -/
theorem nonempty_of_packing (K : Type) [Field K] [CharZero K] [Fintype ι]
    (s : Shape a n m) {σ : ι → Equiv.Perm (Fin n)} {o : Fin n → Fin n → ι}
    (hp : Pivots s σ) (ht : Packing k σ o) :
    ∃ P, Solution (geometricCell K ι n) a m P := by
  let L := FractionRing (R K ι n)
  let f := IsScalarTower.toAlgHom K (R K ι n) L
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hu (i) : IsUnit ((family K k σ o i).map f.toRingHom) := by
    apply unit_of_origin _ _ _ hf
    rw [family_zero]
    exact unit_perm _
  choose g hg using fun i => frame_of_unit _ (hu i)
  have hi : AlgebraicIndependent K (flagEntries g) := by
    have he : flagEntries g = f ∘ outputs (family K k σ o) := by
      funext t
      rw [flagEntries, hg]
      rfl
    rw [he]
    exact (independent_of_jet (family_jet K k σ o)).map' hf
  apply geometric_of_independent_frames s hi
  let A := fun i => (flag K k σ o i).map f.toRingHom
  let B := fun i => (column K k σ o i).map f.toRingHom
  have hG : IsUnit ((1 + shared K σ o).map f.toRingHom) := by
    apply unit_of_origin _ _ _ hf
    rw [origin_add,origin_one,shared_zero,add_zero]
    exact isUnit_one
  apply exists_solution s hG (A := A) (B := B)
  · intro i r c hc
    unfold B
    rw [Matrix.map_apply,Tile.upper K ht i r c hc,map_zero]
  · intro i c hc r hr
    unfold A
    rw [Matrix.map_apply,pivot K hp i c hc o r hr,map_zero]
  · intro i j
    rw [hg,family,Matrix.map_mul,Matrix.map_mul]

end ThreePlane.Profile.Tile
