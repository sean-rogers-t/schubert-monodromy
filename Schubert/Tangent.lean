module

public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
The velocity of a line in two moving subspaces must project to both prescribed
velocities. The quotient by the intersection is the space of compatible pairs.
This holds for arbitrary modules, with no dimension assumptions.
-/

namespace Schubert.Tangent

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (H K : Submodule R V)

/-- Pairs whose images agree modulo the sum. -/
def compatible : Submodule R ((V ⧸ H) × (V ⧸ K)) :=
  LinearMap.ker
    ((Submodule.factor (show H ≤ H ⊔ K from le_sup_left)).comp (LinearMap.fst R _ _) -
     (Submodule.factor (show K ≤ H ⊔ K from le_sup_right)).comp (LinearMap.snd R _ _))

theorem mem_compatible (p : (V ⧸ H) × (V ⧸ K)) :
    p ∈ compatible H K ↔
      Submodule.factor (show H ≤ H ⊔ K from le_sup_left) p.1 =
      Submodule.factor (show K ≤ H ⊔ K from le_sup_right) p.2 := by
  rw [compatible, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The two quotient maps from the quotient by the intersection. -/
def diagonal : (V ⧸ (H ⊓ K)) →ₗ[R] compatible H K :=
  ((Submodule.factor (show H ⊓ K ≤ H from inf_le_left)).prod
   (Submodule.factor (show H ⊓ K ≤ K from inf_le_right))).codRestrict _ (by
    rintro ⟨x⟩
    exact (mem_compatible H K _).mpr rfl)

theorem diagonal_bijective : Function.Bijective (diagonal H K) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    apply (Submodule.Quotient.eq (H ⊓ K)).mpr
    exact ⟨(Submodule.Quotient.eq H).mp (congrArg (fun p => p.val.1) h),
           (Submodule.Quotient.eq K).mp (congrArg (fun p => p.val.2) h)⟩
  · rintro ⟨⟨⟨x⟩, ⟨y⟩⟩, hp⟩
    have hd : x - y ∈ H ⊔ K :=
      (Submodule.Quotient.eq _).mp ((mem_compatible H K _).mp hp)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hd
    refine ⟨(H ⊓ K).mkQ (x - a), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (Submodule.Quotient.eq H (x := x - a) (y := x)).mpr (by
        rw [sub_right_comm, sub_self, zero_sub]
        exact H.neg_mem ha)
    · exact (Submodule.Quotient.eq K (x := x - a) (y := y)).mpr (by
        rw [sub_right_comm, ← e, add_sub_cancel_left]
        exact hb)

/-- The quotient by the intersection is the fiber product over the quotient by the sum. -/
noncomputable def compatibleEquiv : (V ⧸ (H ⊓ K)) ≃ₗ[R] compatible H K :=
  LinearEquiv.ofBijective (diagonal H K) (diagonal_bijective H K)

@[simp] theorem compatibleEquiv_mk (x : V) :
    (compatibleEquiv H K ((H ⊓ K).mkQ x)).val = (H.mkQ x, K.mkQ x) :=
  rfl

/-- Applied to the marked line W, compatibility is necessary and sufficient for
a unique linear velocity with the given two projections. -/
theorem velocity_iff {W : Type*} [AddCommGroup W] [Module R W]
    (X : W →ₗ[R] V ⧸ H) (Y : W →ₗ[R] V ⧸ K) :
    (∀ w, Submodule.factor (show H ≤ H ⊔ K from le_sup_left) (X w) =
          Submodule.factor (show K ≤ H ⊔ K from le_sup_right) (Y w)) ↔
    ∃! Z : W →ₗ[R] V ⧸ (H ⊓ K), ∀ w,
      Submodule.factor (show H ⊓ K ≤ H from inf_le_left) (Z w) = X w ∧
      Submodule.factor (show H ⊓ K ≤ K from inf_le_right) (Z w) = Y w := by
  constructor
  · intro h
    let p := (X.prod Y).codRestrict (compatible H K)
      (fun w => (mem_compatible H K _).mpr (h w))
    let e := compatibleEquiv H K
    refine ⟨e.symm.toLinearMap.comp p, ?_, ?_⟩
    · intro w
      have hw := congrArg Subtype.val (e.apply_symm_apply (p w))
      exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
    · intro Z hZ
      apply LinearMap.ext
      intro w
      apply e.injective
      change e (Z w) = e (e.symm (p w))
      rw [e.apply_symm_apply]
      exact Subtype.ext (Prod.ext (hZ w).1 (hZ w).2)
  · rintro ⟨Z, hZ, _⟩ w
    rw [← (hZ w).1, ← (hZ w).2]
    exact (mem_compatible H K _).mp (diagonal H K (Z w)).property

end Schubert.Tangent
