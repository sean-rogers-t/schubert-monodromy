module

public import Schubert.UnmarkedJacobianPlane
public import Schubert.UnmarkedJacobianRegular

@[expose] public section

/-!
# Differentiating the unmarked determinant tests

For any two lifted planes with a line intersection in the special fiber,
all the unmarked determinants vanish over the dual numbers precisely
when the two velocities agree on that intersection modulo the sum.
Both planes may vary. The proof does not use a graph chart.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u

theorem common {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H P : Submodule K V) (a : V ⧸ H) (b : V ⧸ P) :
    Submodule.factor (show H ≤ H ⊔ P from le_sup_left) a =
      Submodule.factor (show P ≤ H ⊔ P from le_sup_right) b ↔
      ∃ y, H.mkQ y = a ∧ P.mkQ y = b := by
  constructor
  · obtain ⟨u,rfl⟩ := H.mkQ_surjective a
    obtain ⟨v,rfl⟩ := P.mkQ_surjective b
    intro h
    have mem := (Submodule.Quotient.eq (H ⊔ P) (x:=u) (y:=v)).mp h
    obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp mem
    refine ⟨u-x,(Submodule.Quotient.eq H).mpr ?_,(Submodule.Quotient.eq P).mpr ?_⟩
    · rwa [sub_right_comm,sub_self,zero_sub,Submodule.neg_mem_iff]
    · rwa [sub_right_comm,← eq,add_sub_cancel_left]
  · rintro ⟨y,rfl,rfl⟩
    rfl

variable {K α β : Type u} [Field K] [Fintype α] [Fintype β] {m n : ℕ}
  {H : Plane K α β m} {P : Plane K α β n} (U : Lifts H) (W : Lifts P)

theorem lifted_intersection (pos : 0 < Fintype.card α + Fintype.card β)
    (line : finrank K (H.toSubmodule ⊓ P.toSubmodule : Submodule K _) = 1)
    (det : Determinantal U.val W.val)
    (x : Space K α β) (hx : x ∈ H.toSubmodule) (px : x ∈ P.toSubmodule) :
    ∃ y, pair x y ∈ U.val.toSubmodule ∧ pair x y ∈ W.val.toSubmodule := by
  let ρ := (dual K).toRingHom
  have unit : ∀ r, ρ r ≠ 0 → IsUnit r := detects_units (dual K) dual_nil
  have surj : Function.Surjective ρ := fun z => ⟨algebraMap K K[ε] z,rfl⟩
  obtain ⟨L,eq⟩ := line_of_det ρ unit surj U.val W.val det
    (by unfold ρ; rw [U.property,W.property,line])
  have red : (mapPlane ρ L).toSubmodule = H.toSubmodule ⊓ P.toSubmodule := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply le_inf
      · rw [← U.property]
        exact mapPlane_mono _ (eq.le.trans inf_le_left)
      · rw [← W.property]
        exact mapPlane_mono _ (eq.le.trans inf_le_right)
    · rw [line,line_dim pos]
  have hit : x ∈ (mapPlane ρ L).toSubmodule := red.symm ▸
    (show x ∈ (H.toSubmodule ⊓ P.toSubmodule : Submodule K _) from ⟨hx,px⟩)
  have lift : x ∈ mapAmbient (dual K).toRingHom '' (L.toSubmodule : Set _) :=
    (mapPlane_reduce (dual K) L).symm ▸ hit
  obtain ⟨z,hz,rfl⟩ := lift
  refine ⟨rate z,?_⟩
  change pair (value z) (rate z) ∈ _ ∧ pair (value z) (rate z) ∈ _
  rw [pair_eta]
  exact eq.le hz

theorem determinant_iff (pos : 0 < Fintype.card α + Fintype.card β)
    (line : finrank K (H.toSubmodule ⊓ P.toSubmodule : Submodule K _) = 1) :
    Determinantal U.val W.val ↔
      ∀ (x : Space K α β) (hx : x ∈ H.toSubmodule) (px : x ∈ P.toSubmodule),
        Submodule.factor (show H.toSubmodule ≤ H.toSubmodule ⊔ P.toSubmodule from le_sup_left)
          (velocity U ⟨x,hx⟩) =
        Submodule.factor (show P.toSubmodule ≤ H.toSubmodule ⊔ P.toSubmodule from le_sup_right)
          (velocity W ⟨x,px⟩) := by
  constructor
  · intro det x hx px
    obtain ⟨y,hy,py⟩ := lifted_intersection U W pos line det x hx px
    exact (common _ _ _ _).mpr ⟨y,(velocity_mem U _ _ hx).mp hy,(velocity_mem W _ _ px).mp py⟩
  · intro agree
    obtain ⟨x,nx⟩ := finrank_pos_iff_exists_ne_zero.mp
      (show 0 < finrank K (H.toSubmodule ⊓ P.toSubmodule : Submodule K _) by omega)
    obtain ⟨y,hy,py⟩ := (common _ _ _ _).mp (agree x.val x.property.1 x.property.2)
    have nz : value (pair x.val y) ≠ 0 :=
      fun eq => nx (Subtype.ext ((value_pair _ _).symm.trans eq))
    obtain ⟨g,hg⟩ := dual_line_through (pair x.val y) nz
    obtain ⟨L,hL⟩ := line_span _ _ hg
    apply det_of_line (dual K).toRingHom (detects_units (dual K) dual_nil) pos _ _ L
    rw [hL,Submodule.span_singleton_le_iff_mem]
    exact ⟨(velocity_mem U _ _ x.property.1).mpr hy,(velocity_mem W _ _ x.property.2).mpr py⟩

end Schubert.FirstOrder
