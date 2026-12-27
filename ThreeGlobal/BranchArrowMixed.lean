module

public import ThreeGlobal.BranchArrowHeight
public import ThreeGlobal.ExchangeLocalProjection
public import ThreeGlobal.ExchangeMinimum

/-!
# The mixed tuple of two different packets is dependent

The composite from the second packet to the quotient by the first is
nonzero and intertwines their restriction and quotient blocks. If the
mixed tuple were independent, transporting those blocks independently
would give a nonzero infinitesimal motion at the first packet.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {ar : ι → Arrows n L} {r : VectorZ ι n}

namespace PacketChart

variable (g : PacketChart K r)

/-- Keep the first graph, extension and quotient, replacing the
restriction by the restriction from the second packet. -/
def mixedTuple {R : Type} (x y : g.Slot → R) : g.Slot → R
  | .inr ⟨b, .inl i⟩ => y (.inr ⟨b, .inl i⟩)
  | t => x t

theorem mixed_switch {R : Type} (x y : g.Slot → R) (t : g.Slot) :
    (g.mixedTuple x y t = x t ∧ g.mixedTuple y x t = y t) ∨
    (g.mixedTuple x y t = y t ∧ g.mixedTuple y x t = x t) := by
  rcases t with _ | ⟨b, _ | _⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  exact .inl ⟨rfl, rfl⟩

theorem mixed_map {R S : Type} (x y : g.Slot → R) (f : R → S) :
    f ∘ g.mixedTuple x y = g.mixedTuple (f ∘ x) (f ∘ y) := by
  funext t
  rcases t with _ | ⟨b, _ | _⟩ <;> rfl

theorem annihilate (X : g.Graphs L) (h : preserved ar (g.packet X))
    (hz : HomZero ar ⊥ (g.packet X) (g.packet X) ⊤)
    (T : ∀ v : ArmVertex ι n, Matrix (Fin (armDim v)) (Fin (g.inside v)) L)
    (ht : ∀ b, (g.proj X (armTarget b) * T (armTarget b)) * g.restriction X ar b =
      g.quotient X ar b * (g.proj X (armSource b) * T (armSource b))) :
    ∀ v, g.proj X v * T v = 0 := by
  choose D hD using fun v => (g.inc X v).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (g.inc_injective X v))
  let Z : Changes ι n L := fun v => T v * (D v).toMatrix'
  have he (v) : Z v * g.inc X v = T v := by
    have hd := congrArg LinearMap.toMatrix' (hD v)
    rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at hd
    rw [show Z v = _ from rfl, Matrix.mul_assoc, hd, Matrix.mul_one]
  have stable_iff {v w : ArmVertex ι n} (M : Matrix (Fin (armDim w)) (Fin (armDim v)) L) :
      M ∈ stable (g.packet X v) (g.packet X w) ↔
      g.proj X w * (M * g.inc X v) = 0 := by
    rw [← g.inc_range, ← g.proj_kernel]
    constructor
    · intro hm
      apply Matrix.mulVecLin_injective
      apply LinearMap.ext
      intro z
      simp only [mulVecLin_apply, ← mulVec_mulVec, Matrix.zero_mulVec]
      exact hm _ ⟨z, rfl⟩
    rintro hm _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc, hm, Matrix.zero_mulVec]
  have hZ := hz Z (by
    intro v x hx
    change x = 0 at hx
    rw [hx, Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top) (by
      intro b
      rw [stable_iff, deltaAt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        g.restriction_commutes h, ← Matrix.mul_assoc (Z _), he, Matrix.mul_assoc (matrixOf _ _),
        he, ← Matrix.mul_assoc (g.proj X _) (matrixOf _ _), g.quotient_commutes h,
        Matrix.mul_assoc (g.quotient _ _ _), ← Matrix.mul_assoc (g.proj X _) (T _),
        ht, sub_self])
  intro v
  rw [← he]
  exact (stable_iff (Z v)).mp (hZ v)

variable [IsAlgClosed L] [CharZero K] [Fintype ι]

theorem mixed_dependent (q : Problem K ar r) (X Y : g.Graphs L)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (rx : rk (g.packet X) = r) (ry : rk (g.packet Y) = r)
    (ne : g.packet X ≠ g.packet Y) :
    ¬AlgebraicIndependent K (g.mixedTuple (g.parameters X ar) (g.parameters Y ar)) := by
  intro hi
  have hx' := (g.generic_parameters q.free ((rk_nonneg _).trans_eq rx) q.zero hx).1
  obtain ⟨σ, hσ⟩ := match_parameters hi hx'
  have ep (v) : conjugatePlane σ (g.packet X v) = g.packet X v := by
    have h : (X v).map σ.toAlgHom = X v :=
      Matrix.ext fun i j => hσ (.inl ⟨v, i, j⟩)
    rw [conjugatePlane_eq_fieldImage]
    exact ((g.gauge v).plane_map _ σ.toAlgHom).symm.trans (congrArg (g.gauge v).plane h)
  have hu (b) : (g.restriction Y ar b).map σ.toAlgHom = g.restriction X ar b :=
    Matrix.ext fun i j => hσ (.inr ⟨b, .inl (g.inIndex _ i, g.inIndex _ j)⟩)
  have hw (b) : (g.quotient X ar b).map σ.toAlgHom = g.quotient X ar b :=
    Matrix.ext fun i j => hσ (.inr ⟨b, .inr (.inl (g.outIndex _ i, g.outIndex _ j))⟩)
  have h : Balanced ar (g.packet X) := ⟨hx, by rw [rx, q.zero]⟩
  have annih := g.annihilate X hx (h.rigid q.free) (fun v => (g.inc Y v).map σ.toAlgHom) (by
    intro b
    have he : g.proj X (armTarget b) * g.inc Y (armTarget b) * g.restriction Y ar b =
        g.quotient X ar b * (g.proj X (armSource b) * g.inc Y (armSource b)) := by
      rw [Matrix.mul_assoc, ← g.restriction_commutes hy, ← Matrix.mul_assoc,
        g.quotient_commutes hx, Matrix.mul_assoc]
    have hm := congrArg (fun M => Matrix.map M σ.toAlgHom) he
    simp only [Matrix.map_mul, g.fixed_proj σ ep, hu, hw] at hm
    exact hm)
  apply ne
  symm
  apply eq_of_rk_le _ (rx.trans ry.symm).le
  intro v
  have he : g.proj X v * g.inc Y v = 0 := by
    apply Matrix.map_injective σ.toAlgHom.injective
    change (g.proj X v * g.inc Y v).map σ.toAlgHom = (0 : Matrix _ _ L).map σ.toAlgHom
    rw [Matrix.map_mul, g.fixed_proj σ ep, annih, Matrix.map_zero _ (map_zero _)]
  rw [← g.inc_range, ← g.proj_kernel]
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, he, Matrix.zero_mulVec]

end PacketChart

end ThreePlane.Exchange
