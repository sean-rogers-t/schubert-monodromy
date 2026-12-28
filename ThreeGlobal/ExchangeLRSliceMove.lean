module

public import ThreeGlobal.ExchangeLRSlice
public import Mathlib.Analysis.Complex.Cardinality

/-! Left changes of frame, including an extra fixed coordinate flag. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open ThreePlane.Cover

theorem free_pull {I : Type} [Finite I] {x y : I → ℂ}
    (h : AlgebraicIndependent ℚ x)
    (e : ∀ i, x i ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    AlgebraicIndependent ℚ y := by
  let E := IntermediateField.adjoin ℚ (Set.range y)
  have t : AlgebraicIndependent ℚ (fun i => (⟨x i,e i⟩ : E)) :=
    AlgebraicIndependent.of_comp E.val h
  apply entries_independent_of_full_trdeg
  have ht := Cardinal.toNat_le_toNat t.lift_cardinalMk_le_trdeg
    (Cardinal.lift_lt_aleph0.mpr (entries_trdeg_finite ℚ y))
  simpa only [Cardinal.toNat_lift, Cardinal.toNat_mk] using ht

theorem recover (E : IntermediateField ℚ ℂ) {G B : Mat n n}
    (u : IsUnit G.det) (g : ∀ i j, G i j ∈ E) (b : ∀ i j, (G * B) i j ∈ E) :
    ∀ i j, B i j ∈ E := by
  let X : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => ⟨G i j,g i j⟩
  let Y : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => ⟨(G * B) i j,b i j⟩
  have hx : E.val.mapMatrix X = G := rfl
  have hy : E.val.mapMatrix Y = G * B := rfl
  have hu : IsUnit X.det := by
    apply isUnit_iff_ne_zero.mpr
    intro z
    apply u.ne_zero
    rw [← hx,← AlgHom.map_det,z,map_zero]
  have eq : E.val.mapMatrix (X⁻¹ * Y) = B := by
    have hj : G * E.val.mapMatrix (X⁻¹ * Y) = G * B := by
      rw [← hy,← hx,← map_mul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
    have he := congrArg (G⁻¹ * ·) hj
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,
      Matrix.one_mul,Matrix.one_mul] at he
  intro i j
  rw [← eq]
  exact ((X⁻¹ * Y) i j).property

theorem extend [Finite ι] (h : Tangent.Free F) :
    ∃ G : Mat n n, Tangent.Free (plus G F) := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _)
  let u : ι × Fin n × Fin n → Option ι × Fin n × Fin n := fun z => (some z.1,z.2)
  obtain ⟨x,hx,ex⟩ := extend_free (x := entries F) (K := ℚ) h (u := u)
    (by rintro ⟨i,t⟩ ⟨j,s⟩ h; simpa [u] using h)
  let G : Mat n n := Matrix.of fun i j => x (none,j,i)
  have he : x = entries (plus G F) := by
    funext z
    rcases z with ⟨_|i,j,t⟩
    · rfl
    exact ex (i,j,t)
  exact ⟨G,show AlgebraicIndependent ℚ (entries (plus G F)) by rw [← he]; exact hx⟩

theorem fresh [Finite ι] (h : Tangent.Free F) (π : Equiv.Perm (Fin n)) :
    ∃ G : Mat n n, IsUnit G.det ∧ Tangent.Free (fun i => G * plus (perm π) F i) := by
  obtain ⟨G,hg⟩ := extend h
  have u : IsUnit G.det := unit hg none
  refine ⟨G,u,free_pull (x := entries (plus G F)) hg ?_⟩
  let y := entries fun i => G * plus (perm π) F i
  let E := IntermediateField.adjoin ℚ (Set.range y)
  have g (i j : Fin n) : G i j ∈ E := by
    apply IntermediateField.subset_adjoin ℚ
    refine ⟨(none,π.symm j,i),?_⟩
    change (G * perm π) i (π.symm j) = G i j
    rw [mul_perm,π.apply_symm_apply]
  rintro ⟨_|i,j,r⟩
  · exact g r j
  exact recover E (B := F i) u g (fun s t => IntermediateField.subset_adjoin ℚ _
    ⟨(some i,t,s),rfl⟩) r j

end ThreePlane.Compute.LR.Slice
