module

public import ThreeGlobal.ProfileMixed
import Schubert.PenSimpleGeneric
import Mathlib.Tactic.Abel

/-!
# Simultaneous motions of subrepresentations

A projection onto a subspace gives a velocity by differentiation.
The sum formula for the spaces of constrained matrices lets us glue
velocities for two subspaces of unrelated dimensions. A third subspace
can be included whenever two of the three are nested.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

theorem derivative_mulVec (D : Derivation K L L)
    (M : Matrix (Fin m) (Fin n) L) (x : Fin n → L) :
    D ∘ (M *ᵥ x) = M *ᵥ (D ∘ x) + (M.map D) *ᵥ x := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Matrix.map_apply]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def Along (D : Derivation K L L) (X : Matrix (Fin n) (Fin n) L)
    (U : Submodule L (Fin n → L)) : Prop :=
  ∀ x ∈ U, D ∘ x - X *ᵥ x ∈ U

/-- A matrix acting as the identity on a subspace and with image in it. -/
theorem matrix_projection (U : Submodule L (Fin n → L)) :
    ∃ P : Matrix (Fin n) (Fin n) L,
      (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨W, h⟩ := U.exists_isCompl
  refine ⟨(U.projection W h).toMatrix', fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem h x
  · rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_of_mem_left h hx

theorem one_velocity (D : Derivation K L L) (U : Submodule L (Fin n → L)) :
    ∃ X, Along D X U := by
  obtain ⟨P, hp, hfix⟩ := matrix_projection U
  refine ⟨P.map D, fun x hx => ?_⟩
  have h := derivative_mulVec D P x
  rw [hfix x hx] at h
  rw [h, add_sub_cancel_right]
  exact hp _

private theorem Along.sub {D : Derivation K L L}
    {X M : Matrix (Fin n) (Fin n) L} {U : Submodule L (Fin n → L)}
    (h : Along D X U) (hm : M ∈ stable U U) : Along D (X - M) U := by
  intro x hx
  rw [Matrix.sub_mulVec, sub_sub_eq_add_sub, add_sub_right_comm]
  exact U.add_mem (h x hx) (hm x hx)

private theorem pair_velocity (D : Derivation K L L) (A B : Submodule L (Fin n → L)) :
    ∃ X, Along D X A ∧ Along D X B := by
  obtain ⟨X, hx⟩ := one_velocity D A
  obtain ⟨Y, hy⟩ := one_velocity D B
  have h : X - Y ∈ stable A A ⊔ stable B B := by
    rw [stable_sup]
    intro x h
    have e := (A ⊔ B).sub_mem (Submodule.mem_sup_right (hy _ h.2))
      (Submodule.mem_sup_left (hx _ h.1))
    rw [sub_sub_sub_cancel_left] at e
    rw [Matrix.sub_mulVec]
    exact e
  obtain ⟨U, hu, V, hv, e⟩ := Submodule.mem_sup.mp h
  refine ⟨X - U, hx.sub hu, ?_⟩
  have eq : X - U = Y - -V := by
    rw [sub_eq_iff_eq_add.mp e.symm]
    abel
  rw [eq]
  exact hy.sub ((stable B B).neg_mem hv)

/-- Impose the condition on C by modifying a velocity for A and B.
First choose a correction taking B into the intersection. Projecting
its image onto A leaves the values on B and C unchanged. -/
theorem triple_velocity (D : Derivation K L L)
    (A B C : Submodule L (Fin n → L)) (hca : C ≤ A) :
    ∃ X, Along D X A ∧ Along D X B ∧ Along D X C := by
  obtain ⟨X, ha, hb⟩ := pair_velocity D A B
  obtain ⟨Y, hc⟩ := one_velocity D C
  have h : X - Y ∈ stable B (A ⊓ B) ⊔ stable C C := by
    rw [stable_sup]
    intro x hx
    have hi : D ∘ x - X *ᵥ x ∈ A ⊓ B := ⟨ha _ (hca hx.2), hb _ hx.1⟩
    have e := ((A ⊓ B) ⊔ C).sub_mem (Submodule.mem_sup_right (hc _ hx.2))
      (Submodule.mem_sup_left hi)
    rw [sub_sub_sub_cancel_left] at e
    rw [Matrix.sub_mulVec]
    exact e
  obtain ⟨U, hu, V, hv, e⟩ := Submodule.mem_sup.mp h
  have hc' : Along D (X - U) C := by
    have eq : X - U = Y - -V := by
      rw [sub_eq_iff_eq_add.mp e.symm]
      abel
    rw [eq]
    exact hc.sub ((stable C C).neg_mem hv)
  obtain ⟨P, hp, hfix⟩ := matrix_projection A
  refine ⟨X - P * U, ha.sub ?_, hb.sub ?_, ?_⟩
  · intro x _
    rw [← Matrix.mulVec_mulVec]
    exact hp _
  · intro x hx
    rw [← Matrix.mulVec_mulVec, hfix _ (hu _ hx).1]
    exact (hu _ hx).2
  · intro x hx
    have hu' := A.sub_mem (hca (hc' x hx)) (ha _ (hca hx))
    rw [sub_sub_sub_cancel_left, Matrix.sub_mulVec, sub_sub_cancel] at hu'
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hfix _ hu', ← Matrix.sub_mulVec]
    exact hc' x hx

theorem arrow_velocity {D : Derivation K L L}
    {A : Submodule L (Fin n → L)} {B : Submodule L (Fin m → L)}
    {X : Matrix (Fin n) (Fin n) L} {Y : Matrix (Fin m) (Fin m) L}
    {M : Matrix (Fin m) (Fin n) L}
    (ha : Along D X A) (hb : Along D Y B) (hm : M ∈ stable A B) :
    M.map D - (Y * M - M * X) ∈ stable A B := by
  intro x hx
  have ht := B.sub_mem (hb _ (hm x hx)) (hm _ (ha x hx))
  rw [derivative_mulVec, Matrix.mulVec_sub] at ht
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  convert ht using 1
  abel

variable [CharZero K] [Fintype ι] {ar : ι → Arrows n L}

private theorem prescribe (hi : AlgebraicIndependent K (entries ar)) (N : Motions ι n L) :
    ∃ D : Derivation K L L, ∀ b, N b = (matrixOf ar b).map D := by
  let : Fintype (Entry ι n) := Fintype.ofFinite _
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe hi (fun t => N t.1 t.2.1 t.2.2)
  refine ⟨D, fun b => ?_⟩
  ext i j
  exact (hD ⟨b,i,j⟩).symm

/-- Simultaneous motion for two packets on the same independent arrows.
The ranks of the two packets may differ at every vertex. -/
theorem pair_motion (hi : AlgebraicIndependent K (entries ar)) {A B : Packet ι n L}
    (ha : preserved ar A) (hb : preserved ar B) (N : Motions ι n L) :
    ∃ X : Changes ι n L, ∀ b : ArmArrow ι n,
      (N b - deltaAt ar X b ∈ stable (A (armSource b)) (A (armTarget b))) ∧
      (N b - deltaAt ar X b ∈ stable (B (armSource b)) (B (armTarget b))) := by
  obtain ⟨D, hD⟩ := prescribe hi N
  choose X hA hB using fun v => pair_velocity D (A v) (B v)
  refine ⟨X, fun b => ?_⟩
  rw [hD b, deltaAt]
  exact ⟨arrow_velocity (hA _) (hA _) (ha b), arrow_velocity (hB _) (hB _) (hb b)⟩

/-- Simultaneous motion for two packets and a third inside the first.
The second packet is unrestricted. -/
theorem triple_motion (hi : AlgebraicIndependent K (entries ar)) {A B C : Packet ι n L}
    (ha : preserved ar A) (hb : preserved ar B) (hc : preserved ar C)
    (hca : C ≤ A) (N : Motions ι n L) :
    ∃ X : Changes ι n L, ∀ b : ArmArrow ι n,
      (N b - deltaAt ar X b ∈ stable (A (armSource b)) (A (armTarget b))) ∧
      (N b - deltaAt ar X b ∈ stable (B (armSource b)) (B (armTarget b))) ∧
      (N b - deltaAt ar X b ∈ stable (C (armSource b)) (C (armTarget b))) := by
  obtain ⟨D, hD⟩ := prescribe hi N
  choose X hA hB hC using fun v => triple_velocity D (A v) (B v) (C v) (hca v)
  refine ⟨X, fun b => ?_⟩
  rw [hD b, deltaAt]
  exact ⟨arrow_velocity (hA _) (hA _) (ha b), arrow_velocity (hB _) (hB _) (hb b),
    arrow_velocity (hC _) (hC _) (hc b)⟩

/-- In particular, a flag of three subrepresentations moves simultaneously. -/
theorem chain_motion (hi : AlgebraicIndependent K (entries ar)) {A B C : Packet ι n L}
    (ha : preserved ar A) (hb : preserved ar B) (hc : preserved ar C)
    (hab : A ≤ B) (hbc : B ≤ C) (N : Motions ι n L) :
    ∃ X : Changes ι n L, ∀ b : ArmArrow ι n,
      (N b - deltaAt ar X b ∈ stable (A (armSource b)) (A (armTarget b))) ∧
      (N b - deltaAt ar X b ∈ stable (B (armSource b)) (B (armTarget b))) ∧
      (N b - deltaAt ar X b ∈ stable (C (armSource b)) (C (armTarget b))) := by
  obtain ⟨X, hX⟩ := triple_motion hi hc hb ha (hab.trans hbc) N
  exact ⟨X, fun b => ⟨(hX b).2.2, (hX b).2.1, (hX b).1⟩⟩

end ThreePlane.Exchange
