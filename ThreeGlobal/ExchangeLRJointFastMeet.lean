module

public import ThreeGlobal.ExchangeLRSaturateEuler
public import ThreeGlobal.ExchangeThreeBetween

/-!
# A bound on every displacement step

Even if a balanced packet has skipped marks, its space equals the full
pullback from the center at every positive jump. Between jumps, two
packets of the same rank use the very same injective arrows. Therefore
their displacement is weakly increasing towards the center.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open Module ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR.Saturate

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r : VectorZ ι n}

private theorem at_jump {u v : Fin (n+1) → ℤ}
    (hu : ∀ j : Fin n, u j.castSucc ≤ u j.succ) (h₀ : 0 ≤ u 0) (hv : 0 ≤ v)
    (h : armForm u v 0 = 0) (j : Fin n) (hj : u j.castSucc < u j.succ) :
    v j.succ = 0 := by
  have le (i : Fin n) (_ : i ∈ Finset.univ) :
      u i.castSucc * v i.succ ≤ u i.succ * v i.succ :=
    mul_le_mul_of_nonneg_right (hu i) (hv i.succ)
  have a := Finset.sum_le_sum le
  have b := mul_nonneg h₀ (show 0 ≤ v 0 from hv 0)
  rw [armForm,Fin.sum_univ_succ,mul_zero,zero_add] at h
  have e := (Finset.sum_eq_sum_iff_of_le le).mp (by omega) j (Finset.mem_univ _)
  exact (mul_eq_mul_right_iff.mp e).resolve_left hj.ne

variable [Fintype ι] [CharZero K]

private theorem jump_full (q : Problem K ar r) (Y : Fiber ar r) (i : ι) (j : Fin n)
    (hj : r (some (i,j.castSucc)) < r (some (i,j.succ))) :
    hull ar Y.val (some (i,j.succ)) = Y.val (some (i,j.succ)) := by
  let D := rk (hull ar Y.val) - rk Y.val
  have g : 0 ≤ D := sub_nonneg.mpr (rk_mono (larger Y.property.1))
  have d : D none = 0 := sub_eq_zero.mpr rfl
  have le := mixed q.free Y.property.1 Y.property.1 (keep ar Y.val) le_rfl
    (larger Y.property.1)
  have full := (Y.balanced q.zero).zero
  have e : euler (rk Y.val) D = 0 := by
    apply le_antisymm _ (forward_sum q.free Y.property.1 (larger Y.property.1) rfl)
    rw [sub_right]
    rw [sub_right] at le full
    omega
  rw [euler_arms,d,mul_zero,zero_add] at e
  have non (a : ι) (_ : a ∈ Finset.univ) : 0 ≤ armForm
      (fun t => rk Y.val (some (a,t))) (fun t => D (some (a,t))) 0 :=
    forward (fun s => increasing q.free Y.property.1 (a,some s))
      (rk_nonneg _ _) (fun _ => g _)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg non).mp e i (Finset.mem_univ _)
  rw [← Y.property.2] at hj
  have eq := at_jump (fun s => increasing q.free Y.property.1 (i,some s))
    (rk_nonneg _ _) (fun _ => g _) zero j hj
  have rank : rk (hull ar Y.val) (some (i,j.succ)) = rk Y.val (some (i,j.succ)) :=
    sub_eq_zero.mp eq
  exact (Submodule.eq_of_le_of_finrank_eq (larger Y.property.1 _)
    (Int.ofNat_inj.mp rank.symm)).symm

omit [CharZero K] in
private theorem flat_image (q : Problem K ar r) (X : Fiber ar r) (b : ArmArrow ι n)
    (he : r (armSource b) = r (armTarget b)) :
    (X.val (armSource b)).map (matrixOf ar b).mulVecLin = X.val (armTarget b) := by
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr (X.property.1 b))
  rw [← (Submodule.equivMapOfInjective _ (arrow_inj q.free b) _).finrank_eq]
  rw [← X.property.2] at he
  exact Int.ofNat_inj.mp he

theorem overlap (q : Problem K ar r) (X Y : Fiber ar r) :
    X.val ⊓ hull ar Y.val ≤ Y.val := by
  rintro (_|⟨i,j⟩)
  · exact inf_le_right
  induction j using Fin.induction with
  | zero =>
    have h : X.val (some (i,0)) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      have a := Submodule.finrank_le (X.val (some (i,0)))
      rw [finrank_pi,Fintype.card_fin] at a
      exact Nat.eq_zero_of_le_zero a
    exact inf_le_left.trans (h.le.trans bot_le)
  | succ j ih =>
    have inc := increasing q.free X.property.1 (i,some j)
    rw [X.property.2] at inc
    rcases inc.eq_or_lt with he|he
    · intro u hu
      have hx : u ∈ X.val (armTarget (i,some j)) := hu.1
      rw [← flat_image q X _ he] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      apply Y.property.1 (i,some j)
      apply ih
      refine ⟨hv,?_⟩
      change v ∈ hull ar Y.val (armSource (i,some j))
      rw [hull_at]
      exact hu.2
    rw [Pi.inf_apply,jump_full q Y i j he]
    exact inf_le_right

theorem step_shift (q : Problem K ar r) (X Y : Fiber ar r) (b : ArmArrow ι n) :
    shift X.val Y.val (armSource b) ≤ shift X.val Y.val (armTarget b) := by
  let a := armSource b
  let c := armTarget b
  let f := (matrixOf ar b).mulVecLin
  have eq : X.val a ⊓ ((X.val ⊓ Y.val) c).comap f = (X.val ⊓ Y.val) a := by
    apply le_antisymm
    · intro v hv
      have hu : f v ∈ hull ar Y.val c := larger Y.property.1 c hv.2.2
      refine ⟨hv.1,overlap q X Y a ⟨hv.1,?_⟩⟩
      change v ∈ hull ar Y.val (armSource b)
      rw [hull_at]
      exact hu
    exact le_inf inf_le_left (fun _ hx => (X.property.1.inf Y.property.1) b _ hx)
  have hh := dim_image f (X.val a) ((X.val ⊓ Y.val) c)
  rw [eq] at hh
  have le : (X.val ⊓ Y.val) c ⊔ (X.val a).map f ≤ X.val c :=
    sup_le inf_le_left (Submodule.map_le_iff_le_comap.mpr (X.property.1 b))
  have ht := Submodule.finrank_mono le
  change (finrank L (X.val a) : ℤ) - finrank L ((X.val ⊓ Y.val) a) ≤
    (finrank L (X.val c) : ℤ) - finrank L ((X.val ⊓ Y.val) c)
  exact hh.trans_le (sub_le_sub (Int.ofNat_le.mpr ht) le_rfl)

end ThreePlane.Exchange.Algorithm.Joint.Fast
