module

public import ThreeGlobal.ExchangeLocalProjection

/-!
# The action on balanced cuts

A cut inside a packet is a subrepresentation of the restriction block.
A cut containing the packet is determined by a subrepresentation of
the quotient block. For a balanced cut, agreement of the field actions
on algebraic elements over that block suffices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ} {r : VectorZ ι n}

private theorem fixed_mulVec (σ : L ≃ₐ[K] L) {M : Matrix (Fin m) (Fin n) L}
    (hm : M.map σ.toAlgHom = M) (x : Fin n → L) :
    σ ∘ (M *ᵥ x) = M *ᵥ (σ ∘ x) := by
  have h : σ ∘ (M *ᵥ x) = M.map σ.toAlgHom *ᵥ (σ ∘ x) :=
    funext (σ.toAlgHom.toRingHom.map_mulVec M x)
  rwa [hm] at h

private theorem conjugate_map (σ : L ≃ₐ[K] L) {M : Matrix (Fin m) (Fin n) L}
    (hm : M.map σ.toAlgHom = M) (U : Submodule L (Fin n → L)) :
    conjugatePlane σ (U.map M.mulVecLin) = (conjugatePlane σ U).map M.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨σ ∘ x, ⟨x, hx, rfl⟩, (fixed_mulVec σ hm x).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, fixed_mulVec σ hm x⟩

private theorem conjugate_comap (σ : L ≃ₐ[K] L) {M : Matrix (Fin m) (Fin n) L}
    (hm : M.map σ.toAlgHom = M) (U : Submodule L (Fin m → L)) :
    conjugatePlane σ (U.comap M.mulVecLin) = (conjugatePlane σ U).comap M.mulVecLin := by
  have hinv : M.map σ.symm.toAlgHom = M := by
    ext i j
    apply σ.injective
    change σ (σ.symm (M i j)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact (congrArg (fun N => N i j) hm).symm
  ext x
  rw [mem_conjugatePlane, Submodule.mem_comap, Submodule.mem_comap, mem_conjugatePlane]
  exact (congrArg (· ∈ U) (fixed_mulVec σ.symm hinv x)).symm.to_iff

namespace PacketChart

variable (g : PacketChart K r) {X : g.Graphs L} {ar : ι → Arrows n L}
    {I J : Packet ι n L}

def below (X : g.Graphs L) (I : Packet ι n L) : Block.Subspaces g.inside L :=
  fun v => (I v).comap (g.inc X v).mulVecLin

def above (X : g.Graphs L) (J : Packet ι n L) : Block.Subspaces g.outside L :=
  fun v => (J v).map (g.proj X v).mulVecLin

theorem below_keeps (h : preserved ar (g.packet X)) (hi : preserved ar I) :
    Block.keeps (g.restriction X ar) (g.below X I) := by
  intro b x hx
  rw [below, Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← g.restriction_commutes h,
    ← mulVec_mulVec]
  exact hi b _ hx

theorem above_keeps (h : preserved ar (g.packet X)) (hj : preserved ar J) :
    Block.keeps (g.quotient X ar) (g.above X J) := by
  rintro b _ ⟨x, hx, rfl⟩
  refine ⟨matrixOf ar b *ᵥ x, hj b _ hx, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g.quotient_commutes h, mulVec_mulVec]

theorem recover_below (hle : I ≤ g.packet X) (v : ArmVertex ι n) :
    (g.below X I v).map (g.inc X v).mulVecLin = I v :=
  Submodule.map_comap_eq_of_le (by rw [g.inc_range]; exact hle v)

theorem recover_above (hle : g.packet X ≤ J) (v : ArmVertex ι n) :
    (g.above X J v).comap (g.proj X v).mulVecLin = J v :=
  Submodule.comap_map_eq_self (by rw [g.proj_kernel]; exact hle v)

theorem rank_below (hle : I ≤ g.packet X) :
    Block.ranks (g.below X I) = rk I := by
  funext v
  have h := (Submodule.equivMapOfInjective _ (g.inc_injective X v) (g.below X I v)).finrank_eq
  rw [g.recover_below hle] at h
  exact congrArg Nat.cast h

theorem rank_above (hle : g.packet X ≤ J) :
    Block.ranks (g.above X J) = rk J - rk (g.packet X) := by
  funext v
  have h := dim_image (g.proj X v).mulVecLin (J v) ⊥
  rw [bot_sup_eq, finrank_bot, Nat.cast_zero, sub_zero, ← LinearMap.ker,
    g.proj_kernel, inf_of_le_right (hle v)] at h
  exact h.symm

variable [Infinite K] [Fintype ι]

/-- The action on all balanced lower cuts is read from the algebraic
closure of the restriction coordinates. -/
theorem agree_below (h : preserved ar (g.packet X))
    (hind : AlgebraicIndependent K (Block.values (g.restriction X ar)))
    (σ τ : L ≃ₐ[K] L)
    (hσ : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v)
    (hτ : ∀ v, conjugatePlane τ (g.packet X v) = g.packet X v)
    (heq : ∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (Block.values
      (g.restriction X ar)))) z → τ z = σ z)
    (hi : preserved ar I) (hle : I ≤ g.packet X)
    (he : euler (rk I) (rk (g.packet X) - rk I) = 0)
    (v : ArmVertex ι n) : conjugatePlane τ (I v) = conjugatePlane σ (I v) := by
  have ha := Block.agree hind (g.below_keeps h hi)
    (by rw [g.rank_below hle, g.rank_inside X]; exact he) σ τ heq v
  rw [← g.recover_below hle v, conjugate_map τ (g.fixed_inc τ hτ _),
    conjugate_map σ (g.fixed_inc σ hσ _), ha]

/-- The action on all balanced upper cuts is read from the algebraic
closure of the quotient coordinates. -/
theorem agree_above (h : preserved ar (g.packet X))
    (hind : AlgebraicIndependent K (Block.values (g.quotient X ar)))
    (σ τ : L ≃ₐ[K] L)
    (hσ : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v)
    (hτ : ∀ v, conjugatePlane τ (g.packet X v) = g.packet X v)
    (heq : ∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (Block.values
      (g.quotient X ar)))) z → τ z = σ z)
    (hj : preserved ar J) (hle : g.packet X ≤ J)
    (he : euler (rk J - rk (g.packet X)) (dims ι n - rk J) = 0)
    (v : ArmVertex ι n) : conjugatePlane τ (J v) = conjugatePlane σ (J v) := by
  have ha := Block.agree hind (g.above_keeps h hj)
    (by rw [g.rank_above hle, g.rank_outside X, sub_sub_sub_cancel_right]; exact he) σ τ heq v
  rw [← g.recover_above hle v, conjugate_comap τ (g.fixed_proj τ hτ _),
    conjugate_comap σ (g.fixed_proj σ hσ _), ha]

end PacketChart

end ThreePlane.Exchange
