module

public import ThreeGlobal.BranchBendMove
public import ThreeGlobal.BranchCoreAgree

/-!
# A failure of mixed flatness gives a specialization through a critical pair
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Duo
open Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}
    {r t : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}
    {f : fixing K ar} {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}
    {X : Fiber ar r} {Y : Fiber ar t}


theorem image_graph {g : PacketChart K r} (U : g.Graphs R) (j : R →ₐ[K] L) :
    imageAt (g.splitProj U) j = g.evalAt U j := by
  funext v
  rw [imageAt,g.proj_map]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact g.proj_mem _ _ z
  intro z hz
  exact ⟨z,g.proj_fix _ _ _ hz⟩

theorem relative_zero {H T : Packet ι n L} {Z : Changes ι n L}
    (h : Z ∈ linearSystem (H ⊓ T) (H ⊔ T)) :
    relativeRank H T Z = 0 := by
  rw [relativeRank,sup_eq_left.mpr,sub_self]
  intro v
  rintro _ ⟨z,hz,rfl⟩
  exact h v (Set.mem_univ _) z hz

variable [CharZero K] [Fintype ι] [IsLocalHom ρ]

/-- Straighten the first packet so its sum with the second has
constant rank. The lost rank becomes the rank of a morphism from
their intersection to the quotient by their sum. -/
theorem straighten (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (q : Problem K ar r) (p : Problem K ar t)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (h : preserved a d.special) (k : preserved a e.special) (loss : ¬ Flat d e) :
    ∃ (b : ι → Arrows n L) (w : Entry ι n → R) (P Q : Changes ι n R) (Z : Changes ι n L),
      j ∘ w = entries b ∧ ρ ∘ w = entries a ∧ ¬ AlgebraicIndependent K (entries b) ∧
      (∀ v, P v * P v = P v) ∧ (∀ v, Q v * Q v = Q v) ∧
      preserved b (imageAt P j) ∧ preserved b (imageAt Q j) ∧
      rk (imageAt P j) = r ∧ rk (imageAt Q j) = t ∧
      imageAt P ρ = d.special ∧ imageAt Q ρ = e.special ∧
      (∀ c, deltaAt b Z c ∈ stable ((imageAt P j ⊓ imageAt Q j) (armSource c))
        ((imageAt P j ⊔ imageAt Q j) (armTarget c))) ∧
      relativeRank (imageAt P j) (imageAt Q j) Z =
        rk (X.val ⊔ Y.val) - rk (d.special ⊔ e.special) := by
  let P := d.g.splitProj d.U
  let Q := e.g.splitProj e.U
  have hp (v) : P v * P v = P v := d.g.proj_absorb _ _ _
  have hq (v) : Q v * Q v = Q v := e.g.proj_absorb _ _ _
  choose s hs using fun v => exists_split (P v) (Q v) (hp v) (hq v) ρ
  have up : imageAt P j = X.val := (image_graph d.U j).trans d.first
  have uq : imageAt Q j = Y.val := (image_graph e.U j).trans e.first
  have sp : imageAt P ρ = d.special := image_graph d.U ρ
  have sq : imageAt Q ρ = e.special := image_graph e.U ρ
  have sp' := (adjusted_ρ s ρ hs).trans sp
  have rp := (imageAt_rank _ (adjusted_idem s hp) j ρ).trans ((congrArg rk sp').trans d.rank)
  have rq := (congrArg rk uq).trans Y.property.2
  have keep : preserved ar (imageAt P j) := up.symm ▸ X.property.1
  have keep' : preserved ar (imageAt Q j) := uq.symm ▸ Y.property.1
  have v := adjusted_stable s j x ex hp keep
  have u := original_stable s j x ex keep'
  have tan := infinitesimal s j x ex hp keep keep'
  have rank := dimension s j ρ hp hs
  conv_rhs at rank => rw [up,uq,sp,sq]
  refine ⟨change s j x,adjustedEntries s x,adjusted s,Q,velocity s j,
    (entries_unpack _).symm,Bend.special s ρ x ey hp hs (sp.symm ▸ h) (sq.symm ▸ k),
    ?_,adjusted_idem s hp,hq,v,u,rp,rq,sp',sq,tan,rank⟩
  intro hi
  have z := mixed_zero hi ⟨v,by rw [rp,q.zero]⟩ ⟨u,by rw [rq,p.zero]⟩ tan
  exact loss (sub_eq_zero.mp (rank.symm.trans (relative_zero z)))

end Branch.Duo

end ThreePlane.Exchange
