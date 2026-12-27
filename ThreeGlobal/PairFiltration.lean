module

public import ThreeGlobal.PairFramesChain
public import ThreeGlobal.PairMarked

/-!
# Subspaces along the whole flag

Only the marked dimensions must be exact. Between successive marks we
propagate the last subspace, even if the actual intersection jumps.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Frame ThreePlane.Bridge

variable {A : Type} [CommRing A] {n k h t : ℕ}
    {H : Submodule A (Fin n → A)}

theorem Good.image {U : Submodule A (Fin t → A)}
    (g : Good h U) {X : Matrix (Fin n) (Fin t) A}
    (hs : ∃ D : Matrix (Fin t) (Fin n) A, D * X = 1) :
    Good h (U.map X.mulVecLin) := by
  obtain ⟨Y,E,he,rfl⟩ := g
  obtain ⟨D,hd⟩ := hs
  refine ⟨X * Y,E * D,?_,?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hd, Matrix.one_mul, he]
  · rw [mulVecLin_mul, LinearMap.range_comp]

theorem Good.pull {X : Matrix (Fin n) (Fin t) A}
    (g : Good h H) (le : H ≤ X.mulVecLin.range)
    (hs : ∃ D : Matrix (Fin t) (Fin n) A, D * X = 1) :
    Good h (H.comap X.mulVecLin) := by
  obtain ⟨Y,E,he,rfl⟩ := g
  obtain ⟨D,hd⟩ := hs
  have hy : X * (D * Y) = Y := by
    ext i j
    exact congrFun (range_proj hd (le (show Y.col j ∈ Y.mulVecLin.range from
      ⟨Pi.single j 1, Matrix.mulVec_single_one Y j⟩))) i
  refine ⟨D * Y, E * X, by rw [Matrix.mul_assoc, hy, he], ?_⟩
  have hi : Function.Injective X.mulVecLin := fun u v h => by
    have hu := congrArg D.mulVec h
    simpa only [mulVecLin_apply, mulVec_mulVec, hd, one_mulVec] using hu
  apply Submodule.map_injective_of_injective hi
  rw [Submodule.map_comap_eq_of_le le, ← LinearMap.range_comp, ← mulVecLin_mul, hy]

theorem Good.zero (g : Good 0 H) : H = ⊥ := by
  obtain ⟨X,_,_,rfl⟩ := g
  rw [range_mulVecLin]
  simp

variable (f : OpenArrows n A)

theorem OpenArrows.split (j : Fin (n+1)) :
    ∃ D : Matrix (Fin j.val) (Fin n) A, D * f.val.comp j = 1 := by
  let M := leading j (f.val.comp j)
  refine ⟨M⁻¹ * leading j (1 : Matrix (Fin n) (Fin n) A), ?_⟩
  rw [Matrix.mul_assoc, ← leading_mul, Matrix.one_mul]
  exact Matrix.nonsing_inv_mul M (f.property j)

/-- Pull a chain in the ambient space back through the chosen frames. -/
theorem chain_of_images {d : Fin (n+1) → ℕ}
    (U : Fin (n+1) → Submodule A (Fin n → A)) (good : ∀ j, Good (d j) (U j))
    (mon : Monotone U) (le : ∀ j, U j ≤ H) (inside : ∀ j, U j ≤ (f.val.comp j).mulVecLin.range) :
    Nonempty (Chain d f.val H) := by
  refine ⟨fun j => (U j).comap (f.val.comp j).mulVecLin,
    fun j => (good j).pull (inside j) (f.split j), ?_, ?_⟩
  · intro j x hx
    change f.val.comp j.castSucc *ᵥ x ∈ U j.castSucc at hx
    rw [Arrows.comp_castSucc, ← mulVec_mulVec] at hx
    exact mon (Fin.castSucc_le_succ j) hx
  · intro x hx
    change f.val.comp (Fin.last n) *ᵥ x ∈ U _ at hx
    rw [Arrows.comp_last] at hx
    exact le _ hx

variable {d : Fin (n+1) → ℕ} {ar : Arrows n A}

def Chain.image (c : Chain d ar H) (j : Fin (n+1)) : Submodule A (Fin n → A) :=
  (c.W j).map (ar.comp j).mulVecLin

theorem Chain.image_mono (c : Chain d ar H) : Monotone c.image := by
  apply Fin.monotone_iff_le_succ.mpr
  rintro j _ ⟨x,hx,rfl⟩
  exact ⟨_,c.step j x hx,by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
    Arrows.comp_castSucc]⟩

theorem Chain.image_le (c : Chain d ar H) (j : Fin (n+1)) : c.image j ≤ H := by
  rintro _ ⟨x,hx,rfl⟩
  exact c.comp j x hx

theorem Chain.image_good (c : Chain d f.val H) (j : Fin (n+1)) : Good (d j) (c.image j) :=
  (c.good j).image (f.split j)

def count (p : Fin k → Fin (n+1)) (j : Fin (n+1)) : ℕ :=
  (Finset.univ.filter fun i => p i ≤ j).card

theorem count_le (p : Fin k → Fin (n+1)) (j) : count p j ≤ k := by
  simpa [count] using Finset.card_filter_le Finset.univ (fun i => p i ≤ j)

theorem count_mono (p : Fin k → Fin (n+1)) : Monotone (count p) := by
  intro i j ij
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans ij⟩

variable {p : Fin k → Fin (n+1)}

theorem count_mark (hp : StrictMono p) (i) : count p (p i) = i.val + 1 := by
  unfold count
  rw [show (Finset.univ.filter fun j => p j ≤ p i) = Finset.Iic i by
    ext; simp [hp.le_iff_le], Fin.card_Iic]

theorem before_count (hp : StrictMono p) (i) (j) :
    i.val < count p j ↔ p i ≤ j := by
  constructor
  · intro h
    by_contra! hh
    have hz : (Finset.univ.filter fun t => p t ≤ j) ⊆ Finset.Iio i := by
      intro t ht
      exact Finset.mem_Iio.mpr (hp.lt_iff_lt.mp (((Finset.mem_filter.mp ht).2).trans_lt hh))
    have := Finset.card_le_card hz
    rw [Fin.card_Iio] at this
    exact (not_lt_of_ge this) h
  · intro h
    have := count_mono p h
    rw [count_mark hp] at this
    exact this

theorem Chain.unique_on_marks (hp : StrictMono p)
    (c e : Chain (count p) f.val H)
    (hm : ∀ i, c.image (p i) = e.image (p i)) : c = e := by
  apply Chain.ext
  funext j
  apply Submodule.map_injective_of_injective (f := (f.val.comp j).mulVecLin) (f.comp_injective j)
  change c.image j = e.image j
  have g := c.image_good f j
  have g' := e.image_good f j
  by_cases hz : count p j = 0
  · rw [hz] at g g'
    exact g.zero.trans g'.zero.symm
  let i : Fin k := ⟨count p j - 1, by have := count_le p j; omega⟩
  have hl := (before_count hp i j).mp (by dsimp [i]; omega)
  have hd : count p (p i) = count p j := by rw [count_mark hp]; dsimp [i]; omega
  have eq (z : Chain (count p) f.val H) : z.image (p i) = z.image j :=
    (hd ▸ z.image_good f (p i) : Good (count p j) _).eq_of_le (z.image_good f j)
      (z.image_mono hl)
  rw [← eq c, ← eq e, hm]

end ThreePlane.Pair
