module

public import ThreeGlobal.ExchangeThreeMarkTransfer

/-!
# A least upper cut gives a rational quotient

Only the quotient entries are fixed in this argument. The automorphism
need not fix the base packet or the full ambient representation.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix ThreePlane.Pair ThreePlane.Profile Obstruction Block Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {d a b : ArmVertex ι n → ℕ}

open ThreePlane.Frame ThreePlane.Affine PacketChart

variable {r s : VectorZ ι n} {M : Family d L} {A : Subspaces d L}

theorem lift_of_fixed [CharZero K] [IsAlgClosed L] [Fintype ι]
    (h : AlgebraicIndependent K (values M))
    (fixed : ∀ σ : L ≃ₐ[K] L, (∀ i, σ (values M i) = values M i) →
      ∀ v, conjugatePlane σ (A v) = A v)
    (c : Block.Chart K d s) (z : c.Slot → L) (hm : c.outer z = M)
    (ha : ∀ v, (c.gauge v).plane (c.gr z v) = A v) :
    Nonempty (Lift K M (c.family z false) (c.project z)) := by
  apply make_lift h
  · intro v i j
    apply Residual.mem_coord_of_fixed
    intro σ hσ
    have k := c.fixed_slots hm ha σ hσ (fixed σ hσ)
    have eq : (c.project z v).map σ.toAlgHom = c.project z v := by
      rw [Block.Chart.project,← submatrix_map,Matrix.map_mul,graphRows,fromCols_map,
        Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_neg _ (map_neg _),
        show (c.gr z v).map σ.toAlgHom = c.gr z v from Matrix.ext fun i j => k (.inl ⟨v,i,j⟩),
        Gauge.toChart_map]
    exact congrArg (fun B => B i j) eq
  intro e i j
  exact Residual.mem_coord_of_fixed (fun σ hσ =>
    c.fixed_slots hm ha σ hσ (fixed σ hσ) (c.pick false ⟨e,i,j⟩))

variable {g : PacketChart K r} {X : g.Graphs L} {ar : ι → Arrows n L}
    {J : Packet ι n L}

theorem upper_unique [Fintype ι] (keep : preserved ar (g.packet X))
    (cut : Upper ar (g.packet X) s J) (A : Subspaces g.outside L)
    (k : keeps (g.quotient X ar) A) (rank : ranks A = ranks (g.above X J)) :
    A = g.above X J := by
  let B : Packet ι n L := fun v => (A v).comap (g.proj X v).mulVecLin
  have above : g.above X B = A := by
    funext v
    apply Submodule.map_comap_eq_of_surjective
    intro z
    exact ⟨g.push L v *ᵥ z,by rw [mulVecLin_apply,mulVec_mulVec,g.proj_push,one_mulVec]⟩
  have stable : preserved ar B := by
    intro e x hx
    rw [show B _ = _ from rfl,Submodule.mem_comap,mulVecLin_apply,
      mulVec_mulVec,g.quotient_commutes keep,← mulVec_mulVec]
    exact k e _ hx
  have le : g.packet X ≤ B := by
    intro v x hx
    rw [← g.proj_kernel,LinearMap.mem_ker] at hx
    exact Submodule.mem_comap.mpr (hx.symm ▸ (A v).zero_mem)
  have eq : rk B = rk J := by
    rw [← above,g.rank_above le,g.rank_above cut.le] at rank
    exact sub_left_inj.mp rank
  have inc := cut.least _ stable le (by rw [eq,cut.zero])
  rw [← above,eq_of_rk_le inc eq.le]

theorem upper_fixed [Fintype ι] (keep : preserved ar (g.packet X))
    (cut : Upper ar (g.packet X) s J) (σ : L ≃ₐ[K] L)
    (hσ : ∀ i, σ (values (g.quotient X ar) i) = values (g.quotient X ar) i) :
    ∀ v, conjugatePlane σ (g.above X J v) = g.above X J v := by
  let M := g.quotient X ar
  let A := g.above X J
  have k : keeps M (fun v => conjugatePlane σ (A v)) := by
    rintro e _ ⟨x,hx,rfl⟩
    refine ⟨M e *ᵥ x, g.above_keeps keep cut.keep e _ hx,?_⟩
    change σ ∘ (M e *ᵥ x) = M e *ᵥ (σ ∘ x)
    have eq : (M e).map σ.toAlgHom = M e := Matrix.ext fun i j => hσ ⟨e,i,j⟩
    exact (funext (σ.toAlgHom.toRingHom.map_mulVec (M e) x)).trans
      (congrArg (fun B => B *ᵥ (σ ∘ x)) eq)
  exact congrFun (upper_unique keep cut _ k
    (funext fun v => congrArg Nat.cast (conjugatePlane_finrank σ (A v))))

end ThreePlane.Exchange.Triple
