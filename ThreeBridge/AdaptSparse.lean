module

public import ThreeBridge.AdaptRows

/-!
# The sparse parameter equations imply the full Schubert minors

On the sparse matrix the relevant minors have a zero column. Ordinary
multilinearity then gives the tests on all vectors of the plane. This
direction uses no rank assumptions and works over the parameter ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine ThreePlane.Frame

variable {A L ι : Type*} [CommRing A] [Field L] {n k m : ℕ}

theorem hits_initial (j : Fin k) (b : Fin (k - (j.val + 1) + 1) ↪ Fin k) :
    ∃ t, b t ≤ j := by
  by_contra! h
  let f : Fin (k - (j.val + 1) + 1) → Fin (k - (j.val + 1)) :=
    fun t => ⟨(b t).val - (j.val + 1), by have := h t; omega⟩
  have hi : Function.Injective f := by
    intro t u he
    have hv : (b t).val - (j.val + 1) = (b u).val - (j.val + 1) := congrArg Fin.val he
    apply b.injective
    have := h t
    have := h u
    omega
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem sparse_minors {p : Fin k → ℕ} {N : Matrix (Fin n) (Fin k) A}
    (hp : Monotone p) (hz : ∀ j i, p j ≤ i.val → N i j = 0) (j : Fin k) :
    VanishingMinors (k - (j.val + 1) + 1) (suffix N (p j)) := by
  intro a b
  obtain ⟨t,ht⟩ := hits_initial j b
  apply Matrix.det_eq_zero_of_column_eq_zero t
  intro i
  change (if (a i).val < p j then 0 else N (a i) (b t)) = 0
  split
  · rfl
  · exact hz _ _ ((hp ht).trans (by omega))

theorem range_change_basis (X : Matrix (Fin n) (Fin k) A)
    {B : Matrix (Fin k) (Fin k) A} (hu : IsUnit B) :
    (X * B).mulVecLin.range = X.mulVecLin.range := by
  rw [Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  rw [LinearMap.range_eq_top]
  intro v
  exact ⟨B⁻¹ *ᵥ v, by
    rw [mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), one_mulVec]⟩

theorem cuts_from_generators {r : ℕ} {D : Fin n → Fin n → A}
    {X : Matrix (Fin n) (Fin k) A} {W : Submodule A (Fin n → A)}
    (hm : VanishingMinors r (Matrix.of D * X)) (hw : W ≤ X.mulVecLin.range)
    (i : Fin r → Fin n) (x : Fin r → W) :
    (Matrix.of fun a b => rowRead (D (i a)) (x b)).det = 0 := by
  let s := fun j => rowRead (D j)
  let T : Dual A (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A] A := LinearMap.id
  have he : Matrix.of D * X = Matrix.of fun u v => T (s u) (X.col v) := by
    ext u v
    exact (rowRead_apply _ _).symm
  rw [he] at hm
  apply hm.of_spans (s ∘ i) (fun j => (x j).val)
    (fun j => Submodule.subset_span ⟨i j,rfl⟩)
  intro j
  rw [← Matrix.range_mulVecLin]
  exact hw (x j).property

variable {X : Matrix (Fin n) (Fin k) A} {a : ι → Fin k → ℕ} {y : ι × Fin n × Fin n → A}

def SparseAt (p : Fin k → ℕ) (N : Matrix (Fin n) (Fin k) A) : Prop :=
  ∀ j i, p j ≤ i.val → N i j = 0

def AdaptedTo (y : ι × Fin n × Fin n → A) (a : ι → Fin k → ℕ) (m : ℕ)
    (X : Matrix (Fin n) (Fin k) A) : Prop :=
  ∀ i, ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
    SparseAt (prescribedPivots m (a i)) ((cellMatrix y i).adjugate * X * B)

theorem AdaptedTo.rowCuts [Fintype ι] (h : AdaptedTo y a m X) (shape : Shape a n m) :
    RowCuts (cellRows y a m) X.mulVecLin.range := by
  rintro ⟨i,j⟩ s x
  obtain ⟨B,hu,hz⟩ := h i
  refine cuts_from_generators (X := X * B) ?_ (range_change_basis X hu).ge s x
  rw [cellRows, suffixRows_mul, ← Matrix.mul_assoc]
  exact sparse_minors (prescribedPivots_strictMono (shape.rows i) (shape.bound i)).monotone hz j

theorem rowCuts_iff_adapted [IsLocalRing A] [Fintype ι] (shape : Shape a n m)
    {ρ : A →+* L} [IsLocalHom ρ] {H : Submodule L (Fin n → L)}
    (hx : (X.map ρ).mulVecLin.range = H) (hd : finrank L H = k)
    (he : ∀ i j, finrank L ↥(H ⊓ steps (cellFrame (ρ ∘ y)) a m i j) = j.val + 1) :
    RowCuts (cellRows y a m) X.mulVecLin.range ↔ AdaptedTo y a m X := by
  refine ⟨fun h => adapted_cell h ?_ hx hd he, fun h => h.rowCuts shape⟩
  intro j
  exact ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩

end ThreePlane.Bridge

