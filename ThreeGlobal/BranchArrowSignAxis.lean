module

public import ThreeGlobal.BranchArrowSignChart
public import ThreeGlobal.BranchCoreProjector

/-!
# Moving one ramified point by an ambient derivation

Among derivatives of the special arrow tuple with image in the lower
conormal endpoint, some derivative moves the chosen ramified point.
The same arrow change preserves every ramified point. Subtracting a
multiple of this derivative therefore kills one of the two velocities.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar a : ι → Arrows n L} {H P : Packet ι n L} {C F : Changes ι n L}

variable {W : Submodule L (Motions ι n L)} {I S : Packet ι n L}

theorem Core.moving [CharZero K] [Fintype ι] (c : Core ar W I S)
    (ht : (entryIdeal K (entries ar)).height = 1) (h : Balanced ar H)
    (e : attained ar H = W) {X : Changes ι n L}
    (tx : ∀ b, deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b)))
    (obs : (fun b => X (armTarget b) * deltaAt ar X b) ∉ attained ar H) :
    ∃ D : Derivation K L L, (∀ b x, speed D ar b *ᵥ x ∈ I (armTarget b)) ∧
      ¬ ∀ v x, x ∈ H v → D ∘ x ∈ H v := by
  by_contra! hf
  have crit : attained ar H ≠ ⊤ := fun ht' => obs (by rw [ht']; exact Submodule.mem_top)
  obtain ⟨lo, hi⟩ := c.bounds h.keep e
  have inside (N : Motions ι n L) (hn : ∀ b x, N b *ᵥ x ∈ I (armTarget b)) :
      (fun b => X (armTarget b) * N b) ∈ W := by
    have nm : N ∈ W := c.inside N (fun b x _ => hi _ (lo _ (hn b x)))
    obtain ⟨D,rfl⟩ := speed_of_mem ht h.keep crit (e.symm ▸ nm)
    have fix : ∀ v x, x ∈ H v → D ∘ x ∈ H v := hf D hn
    rw [← e]
    refine (mem_attained _).mpr ⟨fun v => -(X v).map D, ?_⟩
    intro b x hx
    have t := (H (armTarget b)).sub_mem (fix _ _ (tx b x hx)) (tx b _ (fix _ _ hx))
    have dd {i : ℕ} (x y : Fin i → L) : D ∘ (x-y) = D ∘ x - D ∘ y :=
      funext fun _ => map_sub D _ _
    simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, derivative_mulVec, dd,
      Matrix.mulVec_add] at t
    simp only [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_neg, speed]
    convert (H (armTarget b)).add_mem t (lo _ (hn b (X (armSource b) *ᵥ x))) using 1
    unfold speed
    abel
  choose U hu eu using fun v => matrix_projection (I v)
  choose V hv ev using fun v => matrix_projection (S v)
  let A : Changes ι n L := fun v => (1-V v) * X v * U v
  choose B hb using fun v => inner_inverse (A v)
  let T : Packet ι n L := fun v => S v ⊔ (X v * U v).mulVecLin.range
  have keep : preserved ar T := by
    intro b x hx
    obtain ⟨u,hu',_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    rw [Matrix.mulVec_add, mulVecLin_apply, ← mulVec_mulVec]
    have a := tx b _ (lo _ (hu _ v))
    rw [deltaAt, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at a
    let y := matrixOf ar b *ᵥ (U (armSource b) *ᵥ v)
    refine Submodule.mem_sup.mpr ⟨_, (S _).sub_mem (c.right b _ hu') (hi _ a), _, ⟨y,rfl⟩,?_⟩
    rw [mulVecLin_apply, ← mulVec_mulVec, eu _ y (c.left b _ (hu _ _)), show y = _ from rfl]
    abel
  have sub : T ≤ S := by
    apply c.high T keep
    intro N hn
    let M : Motions ι n L := fun b =>
      U (armTarget b) * B (armTarget b) * (1-V (armTarget b)) * N b
    have hm := inside M (fun b x => by
      simp only [M, ← mulVec_mulVec]
      exact hu _ _)
    apply (Submodule.sub_mem_iff_left _ hm).mp
    apply c.inside
    intro b x _
    have t := hn b x Submodule.mem_top
    let v := armTarget b
    have he : ∃ y, (1-V v) *ᵥ (N b *ᵥ x) = A v *ᵥ y := by
      obtain ⟨u,hu',_,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp t
      refine ⟨y,?_⟩
      rw [← eq, Matrix.mulVec_add, Matrix.sub_mulVec, one_mulVec, ev _ _ hu',
        sub_self, zero_add, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]
    obtain ⟨y,hy⟩ := he
    let z := (N b - X v * M b) *ᵥ x
    have ea : (1-V v) *ᵥ z = 0 := by
      change (1-V v) *ᵥ ((N b - X v * M b) *ᵥ x) = 0
      rw [Matrix.sub_mulVec (N b), Matrix.mulVec_sub, hy]
      change A v *ᵥ y - (1-V v) *ᵥ ((X v * (U v * B v * (1-V v) * N b)) *ᵥ x) = 0
      simp only [← mulVec_mulVec, hy]
      rw [mulVec_mulVec _ (X v), mulVec_mulVec _ (1-V v), ← Matrix.mul_assoc]
      exact sub_eq_zero.mpr (hb v y).symm
    rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at ea
    change z ∈ S v
    exact ea.symm ▸ hv v z
  apply c.nonzero ht h e tx obs
  intro v x hx
  exact sub v (Submodule.mem_sup_right ⟨x, by
    rw [mulVecLin_apply, ← mulVec_mulVec, eu v x hx]⟩)

end Branch

end ThreePlane.Exchange
