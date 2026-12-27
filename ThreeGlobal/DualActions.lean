module

public import ThreeGlobal.DualSolutions
public import ThreeGlobal.DualChart
public import ThreeBridge.SchemeAction

/-!
# Duality on both generic Schubert actions

The annihilator changes the flags. We undo that change on coefficients
with the inverse of a chosen lift, twisting the Galois group accordingly.
The same twist works on the actual incidence lifts.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Duality

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover

variable (K : Type) [Field K] {ι : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

abbrev CellClosure (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (CellField K ι n)

/-- The flag cell and its image under the lifted polynomial automorphism
are opposite dual frames. -/
theorem paired_lift (e : CellClosure K ι n ≃ₐ[K] CellClosure K ι n)
    (he : ∀ p : CellRing K ι n, e (algebraMap (CellRing K ι n) (CellClosure K ι n) p) =
      algebraMap (CellRing K ι n) (CellClosure K ι n) (chartEquiv K ι n p)) :
    ∃ h : ι → Frame (CellClosure K ι n) (Fin n), Paired (geometricCell K ι n) h ∧
      ∀ i j r, e (geometricCell K ι n i j r) = h i j r := by
  let y := cellOver (CellClosure K ι n) (cellVariables K ι n)
  let h := cellFrame (fun t => e (y t))
  have entries (i : ι) (j r : Fin n) : e (geometricCell K ι n i j r) = h i j r :=
    cell_map e y i j r
  refine ⟨h, ?_, entries⟩
  intro i j l
  simp_rw [← entries, geometricCell_eq_matrix, he]
  simp_rw [← map_mul]
  rw [← map_sum]
  rw [chartEquiv_pair]
  split <;> simp

section Lift

variable (e : CellClosure K ι n ≃ₐ[K] CellClosure K ι n)
    (ψ : (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) ≃*
      (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n))
    (he : ∀ p : CellRing K ι n, e (algebraMap (CellRing K ι n) (CellClosure K ι n) p) =
      algebraMap (CellRing K ι n) (CellClosure K ι n) (chartEquiv K ι n p))
    (hψ : ∀ σ x, ψ σ (e x) = e (σ x))

include he hψ

/-- Fix a lift of the chart involution so the same conjugation can be
used on the solutions, the incidence lifts and the inertia elements. -/
theorem plane_duality_of_lift
    (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    ∃ d : ↥(solutions (geometricCell K ι n) a m) ≃
        ↥(solutions (geometricCell K ι n) (fun i => transpose m (a i)) k),
      ∀ σ P, d (geometricAction K n m a σ P) =
        geometricAction K n k (fun i => transpose m (a i)) (ψ.symm σ) (d P) := by
  obtain ⟨h, hg, he'⟩ := paired_lift K e he
  let d := dualPlanes hg hn ha hb
  let c := changePlanes e he' (fun i => transpose m (a i)) k
  refine ⟨d.trans c.symm, fun σ P => Subtype.ext ?_⟩
  have inv (x : CellClosure K ι n) : ψ.symm σ (e.symm x) = e.symm (σ x) := by
    apply e.injective
    rw [← hψ, ψ.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  change conjugatePlane e.symm (ann (conjugatePlane σ P.val)) =
    conjugatePlane (ψ.symm σ) (conjugatePlane e.symm (ann P.val))
  rw [ann_conjugate, change_conjugate e.symm σ (ψ.symm σ) inv]

/-- Plane and incidence duality for a prescribed lift of the coordinate change. -/
theorem dual_actions_of_lift
    (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    let a' := fun i => transpose m (a i)
    ∃ (d : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a' k))
      (c : GeoPoints (schubertMap K n m a) (CellClosure K ι n) ≃
        GeoPoints (schubertMap K n k a') (CellClosure K ι n)),
      (∀ σ P, d (geometricAction K n m a σ P) = geometricAction K n k a' (ψ.symm σ) (d P)) ∧
      (∀ σ y, c (incidenceAction K n m a σ y) = incidenceAction K n k a' (ψ.symm σ) (c y)) ∧
      ∀ y, fieldLifts (generic_rows K n k a') (hn.trans (Nat.add_comm _ _)) (c y) =
        d (fieldLifts (generic_rows K n m a) hn y) := by
  intro a'
  obtain ⟨d, hd⟩ := plane_duality_of_lift K e ψ he hψ hn ha hb
  have hn' := hn.trans (Nat.add_comm k m)
  let f := fieldLifts (generic_rows K n m a) hn
  let f' := fieldLifts (generic_rows K n k a') hn'
  let c := (f.trans d).trans f'.symm
  have h (y) : f' (c y) = d (f y) := f'.apply_symm_apply _
  refine ⟨d, c, hd, fun σ y => f'.injective ?_, h⟩
  rw [h, show f (incidenceAction K n m a σ y) = geometricAction K n m a σ (f y)
      from incidence_equivariant K a hn σ y, hd,
    show f' (incidenceAction K n k a' (ψ.symm σ) (c y)) =
        geometricAction K n k a' (ψ.symm σ) (f' (c y))
      from incidence_equivariant K a' hn' (ψ.symm σ) (c y), h]

end Lift

/-- The groups use the very same generic cell field. The automorphism
of that field used to identify the flags acts by conjugation on the
absolute Galois group. No assumption on the number of solutions is needed. -/
theorem plane_duality (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    ∃ (ψ : (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) ≃*
        (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n))
      (d : ↥(solutions (geometricCell K ι n) a m) ≃
        ↥(solutions (geometricCell K ι n) (fun i => transpose m (a i)) k)),
      ∀ σ P, d (geometricAction K n m a σ P) =
        geometricAction K n k (fun i => transpose m (a i)) (ψ σ) (d P) := by
  obtain ⟨e, ψ, he, hψ⟩ := lift_coordinates (CellField K ι n) (CellClosure K ι n) (chartEquiv K ι n)
  exact ⟨ψ.symm, plane_duality_of_lift K e ψ he hψ hn ha hb⟩

/-- The two equivalences agree with the map taking a geometric lift
of the incidence projection to its solution plane. -/
theorem dual_actions (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    let a' := fun i => transpose m (a i)
    let G := CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n
    ∃ (ψ : G ≃* G)
      (d : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a' k))
      (c : GeoPoints (schubertMap K n m a) (CellClosure K ι n) ≃
        GeoPoints (schubertMap K n k a') (CellClosure K ι n)),
      (∀ σ P, d (geometricAction K n m a σ P) = geometricAction K n k a' (ψ σ) (d P)) ∧
      (∀ σ y, c (incidenceAction K n m a σ y) = incidenceAction K n k a' (ψ σ) (c y)) ∧
      ∀ y, fieldLifts (generic_rows K n k a') (hn.trans (Nat.add_comm _ _)) (c y) =
        d (fieldLifts (generic_rows K n m a) hn y) := by
  obtain ⟨e, ψ, he, hψ⟩ := lift_coordinates (CellField K ι n) (CellClosure K ι n) (chartEquiv K ι n)
  exact ⟨ψ.symm, dual_actions_of_lift K e ψ he hψ hn ha hb⟩

/-- Full symmetric action is invariant under transposition, in every
rank, on both the spaces of solutions and the actual scheme lifts. -/
theorem duality_transfer (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    let a' := fun i => transpose m (a i)
    (Function.Surjective (geometricAction K n m a) ↔
      Function.Surjective (geometricAction K n k a')) ∧
    (Function.Surjective (incidenceAction K n m a) ↔
      Function.Surjective (incidenceAction K n k a')) := by
  obtain ⟨ψ, d, c, hd, hc, _⟩ := dual_actions K hn ha hb
  exact ⟨surjective_iff d ψ hd, surjective_iff c ψ hc⟩

/-- Dual problems have the same number of geometric generic planes.
This identity does not assume classical Schubert calculus. -/
theorem dual_degree (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (geometricCell K ι n) (fun i => transpose m (a i)) k) := by
  obtain ⟨_, d, _⟩ := plane_duality K hn ha hb
  exact Nat.card_congr d

theorem dual_positive (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    (∃ P, Solution (geometricCell K ι n) a m P) ↔
    (∃ P, Solution (geometricCell K ι n) (fun i => transpose m (a i)) k P) := by
  obtain ⟨_, d, _⟩ := plane_duality K hn ha hb
  constructor
  · rintro ⟨P, hp⟩
    exact ⟨_, (d ⟨P, hp⟩).property⟩
  · rintro ⟨P, hp⟩
    exact ⟨_, (d.symm ⟨P, hp⟩).property⟩

end ThreePlane.Duality
