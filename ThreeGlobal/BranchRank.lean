module

public import ThreeGlobal.BranchRankTransport

/-!
# The vertex ranks of a normalized branch displacement

At a divisorial collision the transported graph difference and the first
nonzero normalized displacement belong to the same tangent line. Both
have image in the common vertical complement and factor through projection
to the special graph. Hence proportionality modulo graph-preserving
changes is actual proportionality of matrices. This proves equality of
all vertex ranks, including when the incidence of pairs has excess.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r : VectorZ ι n}
    {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber ar r}

namespace Branch.Duo

variable {d : Duo f j ρ X} {u : R} [IsDomain R]

theorem Normalized.support (z : d.Normalized u) (hu : u ≠ 0) (v) :
    let P := (d.g.splitProj d.U v).map ρ
    P * z.vel v = 0 ∧ z.vel v * P = z.vel v := by
  let Q := d.g.splitProj d.U v
  have l : Q * z.Z v = 0 := by
    apply smul_right_injective _ hu
    dsimp only
    rw [smul_zero,← Matrix.mul_smul,← z.eq,diff,Matrix.mul_sub,
      PacketChart.proj_absorb,PacketChart.proj_absorb,sub_self]
  have r : z.Z v * Q = z.Z v := by
    apply smul_right_injective _ hu
    dsimp only
    rw [← Matrix.smul_mul,← z.eq,diff,Matrix.sub_mul,
      PacketChart.proj_absorb,PacketChart.proj_absorb]
  change Q.map ρ * (z.Z v).map ρ = 0 ∧ (z.Z v).map ρ * Q.map ρ = (z.Z v).map ρ
  rw [← Matrix.map_mul,← Matrix.map_mul,l,r,Matrix.map_zero _ (map_zero _)]
  exact ⟨rfl,rfl⟩

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

theorem Normalized.proportional (z : d.Normalized u) (hu : u ≠ 0) (nz : z.vel ≠ 0)
    (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    ∃ (l : L →ₐ[K] E) (c : E), c ≠ 0 ∧
      (∀ v, (d.U v).map (l.comp j) = (d.U v).map ρ) ∧
      ∀ v, (d.diff v).map (l.comp j) = c • z.vel v := by
  obtain ⟨l,hl,t⟩ := d.transport q moved hj i x ex ey ht
  obtain ⟨c,hc⟩ := scalar_tangent ht (d.fold q moved hj i x ex ey ht).1
    (z.tangent hu hj x ex ey) (z.nontrivial hu nz) t
  have eq (v) : (d.diff v).map (l.comp j) = c • z.vel v := by
    let P := (d.g.splitProj d.U v).map ρ
    let A := (d.diff v).map (l.comp j)
    have p : P = (d.g.splitProj d.U v).map (l.comp j) := by
      unfold P
      rw [PacketChart.proj_map,PacketChart.proj_map,funext hl]
    have lp : P * A = 0 := by
      unfold A
      rw [p,← Matrix.map_mul,diff,Matrix.mul_sub,
        PacketChart.proj_absorb,PacketChart.proj_absorb,sub_self,Matrix.map_zero _ (map_zero _)]
    have rp : A * P = A := by
      unfold A
      rw [p,← Matrix.map_mul,diff,Matrix.sub_mul,
        PacketChart.proj_absorb,PacketChart.proj_absorb]
    let B := A - c • z.vel v
    have lhs : P * B = 0 := by
      rw [show B = _ from rfl,Matrix.mul_sub,Matrix.mul_smul,lp,(z.support hu v).1,
        smul_zero,sub_self]
    have rhs : B * P = B := by
      rw [show B = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,rp,(z.support hu v).2]
    suffices B = 0 from sub_eq_zero.mp this
    apply Matrix.ext_of_mulVec_single
    intro k
    let H := fun w => (d.U w).map ρ
    have proj : P = d.g.splitProj H v := PacketChart.proj_map d.U ρ v
    have mem : B *ᵥ Pi.single k 1 ∈ d.special v := by
      rw [← rhs,← mulVec_mulVec,proj]
      exact hc v (Set.mem_univ _) _ (PacketChart.proj_mem H v _)
    have fix : P *ᵥ (B *ᵥ Pi.single k 1) = B *ᵥ Pi.single k 1 := by
      rw [proj,PacketChart.proj_fix H v _ mem]
    rw [mulVec_mulVec,lhs] at fix
    exact fix.symm
  refine ⟨l,c,?_,hl,eq⟩
  intro e
  obtain ⟨v,s,t,h⟩ := d.diff_ne moved
  have zero := eq v
  rw [e,zero_smul] at zero
  exact h ((map_eq_zero_iff (l.comp j) (l.injective.comp hj)).mp (congrFun (congrFun zero s) t))

theorem Normalized.vel_rank (z : d.Normalized u) (hu : u ≠ 0) (nz : z.vel ≠ 0)
    (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) (v) :
    ((z.vel v).rank : ℤ) = shift X.val (action K ar r f X).val v := by
  obtain ⟨l,c,hc,_,eq⟩ := z.proportional hu nz q moved hj i x ex ey ht
  rw [← d.diff_rank_embed l v,eq,rank_scale _ hc]

end Branch.Duo
end ThreePlane.Exchange
