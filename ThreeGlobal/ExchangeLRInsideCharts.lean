module

public import ThreeGlobal.ExchangeLRInsidePath

/-!
# Restriction and quotient in the packet chart

Inclusion in the original packet corresponds to a subobject in the
restriction. Containment of the packet corresponds to a subobject in
the quotient, with the original packet rank subtracted.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} {n : ℕ} {r a y : VectorZ ι n} {ar : ι → Arrows n ℂ}

theorem proj_onto (g : PacketChart ℚ r) (x : g.Graphs ℂ) (v : ArmVertex ι n) :
    Function.Surjective (g.proj x v).mulVecLin := by
  have hr := g.rank_above (X := x) (show g.packet x ≤ ⊤ from le_top)
  rw [rk_top,← g.rank_outside x] at hr
  have eq : finrank ℂ (g.above x ⊤ v) = g.outside v := Int.ofNat_inj.mp (congrFun hr v)
  have h : g.above x ⊤ v = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [eq,finrank_top,finrank_pi,Fintype.card_fin]
  intro z
  have hz : z ∈ g.above x ⊤ v := by rw [h]; exact Submodule.mem_top
  obtain ⟨t,_,e⟩ := hz
  exact ⟨t,e⟩

theorem below_iff (g : PacketChart ℚ r) (x : g.Graphs ℂ)
    (h : preserved ar (g.packet x)) (a : VectorZ ι n) :
    Has (g.restriction x ar) a ↔ ∃ Y : Fiber ar a, Y.val ≤ g.packet x := by
  constructor
  · rintro ⟨T,k,rfl⟩
    let A : Packet ι n ℂ := fun v => (T v).map (g.inc x v).mulVecLin
    have le : A ≤ g.packet x := by
      intro v
      rw [← g.inc_range]
      rintro _ ⟨u,_,rfl⟩
      exact ⟨u,rfl⟩
    have hp : preserved ar A := by
      rintro b _ ⟨u,hu,rfl⟩
      refine ⟨_,k b u hu,?_⟩
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,← g.restriction_commutes h,
        mulVec_mulVec]
    have recov : g.below x A = T := funext fun v =>
      Submodule.comap_map_eq_of_injective (g.inc_injective x v) _
    refine ⟨⟨A,hp,?_⟩,le⟩
    rw [← g.rank_below le,recov]
  rintro ⟨Y,le⟩
  exact ⟨_,g.below_keeps h Y.property.1,(g.rank_below le).trans Y.property.2⟩

theorem above_iff (g : PacketChart ℚ r) (x : g.Graphs ℂ)
    (h : preserved ar (g.packet x)) (hr : rk (g.packet x) = r) (y : VectorZ ι n) :
    Has (g.quotient x ar) y ↔ ∃ Y : Fiber ar (r+y), g.packet x ≤ Y.val := by
  constructor
  · rintro ⟨T,k,rfl⟩
    let A : Packet ι n ℂ := fun v => (T v).comap (g.proj x v).mulVecLin
    have le : g.packet x ≤ A := by
      intro v z hz
      rw [← g.proj_kernel,LinearMap.mem_ker] at hz
      change (g.proj x v).mulVecLin z ∈ T v
      rw [hz]
      exact Submodule.zero_mem _
    have hp : preserved ar A := by
      intro b u hu
      change g.proj x (armTarget b) *ᵥ matrixOf ar b *ᵥ u ∈ T _
      rw [mulVec_mulVec,g.quotient_commutes h,← mulVec_mulVec]
      exact k b _ hu
    have recov : g.above x A = T := funext fun v =>
      Submodule.map_comap_eq_of_surjective (proj_onto g x v) _
    refine ⟨⟨A,hp,?_⟩,le⟩
    have e := g.rank_above le
    rw [recov,hr] at e
    rw [e,add_sub_cancel]
  rintro ⟨Y,le⟩
  refine ⟨_,g.above_keeps h Y.property.1,?_⟩
  rw [g.rank_above le,hr,Y.property.2,add_sub_cancel_left]

end ThreePlane.Exchange.Algorithm.Inside
