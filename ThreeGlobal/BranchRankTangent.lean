module

public import ThreeGlobal.BranchRank

/-!
# The intrinsic rank of every nonzero branch tangent

Projection on the source and passage to the quotient on the target
extract the map from the special packet to its quotient. Every nonzero
member of the tangent line gives exactly the original rank vector.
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

/-- The differential on the graph, represented in the ambient coordinates. -/
def normalPart (d : Duo f j ρ X) (Y : Changes ι n E) : Changes ι n E := fun v =>
  (1 - (d.g.splitProj d.U v).map ρ) * Y v * (d.g.splitProj d.U v).map ρ

theorem normalPart_zero (d : Duo f j ρ X) {Y : Changes ι n E}
    (h : Y ∈ linearSystem d.special d.special) (v) : d.normalPart Y v = 0 := by
  let H := fun w => (d.U w).map ρ
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [normalPart,PacketChart.proj_map,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,
    Matrix.one_mulVec]
  have mem := h v (Set.mem_univ _) _ (PacketChart.proj_mem H v (Pi.single i 1))
  rw [PacketChart.proj_fix H v _ mem,sub_self,Matrix.zero_mulVec]

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E] [IsDomain R]

theorem tangent_rank (d : Duo f j ρ X) (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    {Y : Changes ι n E} (ty : Y ∈ tangents a d.special) (ny : Y ∉ linearSystem d.special d.special)
    (v) : ((d.normalPart Y v).rank : ℤ) = shift X.val (action K ar r f X).val v := by
  obtain ⟨l,hl,t⟩ := d.transport q moved hj i x ex ey ht
  obtain ⟨c,hc⟩ := scalar_tangent ht (d.fold q moved hj i x ex ey ht).1 ty ny t
  have eq (k) : (d.diff k).map (l.comp j) = c • d.normalPart Y k := by
    have p : (d.g.splitProj d.U k).map ρ = (d.g.splitProj d.U k).map (l.comp j) := by
      rw [PacketChart.proj_map,PacketChart.proj_map,funext hl]
    have e := d.normalPart_zero hc k
    rw [normalPart,Pi.sub_apply,Pi.smul_apply,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,sub_eq_zero] at e
    rw [normalPart,← e,p,Matrix.sub_mul,Matrix.one_mul,← Matrix.map_mul,
      diff,Matrix.mul_sub,PacketChart.proj_absorb,PacketChart.proj_absorb,sub_self,
      Matrix.map_zero _ (map_zero _),sub_zero,← Matrix.map_mul,
      Matrix.sub_mul,PacketChart.proj_absorb,PacketChart.proj_absorb]
  have ne : c ≠ 0 := by
    intro e
    obtain ⟨k,s,t,h⟩ := d.diff_ne moved
    have zero := eq k
    rw [e,zero_smul] at zero
    exact h ((map_eq_zero_iff (l.comp j) (l.injective.comp hj)).mp (congrFun (congrFun zero s) t))
  rw [← d.diff_rank_embed l v,eq,rank_scale _ ne]

end Branch.Duo
end ThreePlane.Exchange
