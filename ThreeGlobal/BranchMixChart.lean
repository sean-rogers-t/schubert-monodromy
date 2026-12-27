module

public import ThreeGlobal.BranchMixProjector
import Mathlib.Algebra.CharZero.Infinite

/-!
# Choosing a common chart with a dominant incidence projection

A packet at a generic arrow tuple and the special packet are put into
a single system of vertex charts over the base field. The pivot lemma
then lifts the special graph to a graph over the local ring, without
altering the original image at either field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}
    {ar b : ι → Arrows n L} {a : ι → Arrows n E}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}

theorem map_packet (i : L →ₐ[K] E) {ar : ι → Arrows n L} {a : ι → Arrows n E}
    (e : i ∘ entries ar = entries a) {H : Packet ι n L} (hp : preserved ar H) :
    preserved a (fun v => fieldImage i (H v)) := by
  intro b
  have eq : (matrixOf ar b).map i.toRingHom = matrixOf a b :=
    Matrix.ext fun s t => congrFun e ⟨b,s,t⟩
  rw [← eq]
  exact Carries.extend (hp b) i.toRingHom

theorem chart_imageAt [CharZero K] [Fintype ι]
    (q : Problem K ar r) (X : Fiber ar r)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (i : L →ₐ[K] E) (P : Changes ι n R)
    (hp : ∀ v, P v * P v = P v) (rp : rk (imageAt P j) = r) :
    ∃ (g : PacketChart K r) (U : g.Graphs R) (z : g.Slot → E),
      g.evalAt U j = imageAt P j ∧ g.evalAt U ρ = imageAt P ρ ∧
      AlgebraicIndependent K (g.recover z) := by
  let c := unpack (i ∘ entries ar)
  have ec : i ∘ entries ar = entries c := (entries_unpack _).symm
  let H : Packet ι n E := fun v => fieldImage i (X.val v)
  have keep : preserved c H := map_packet i ec X.property.1
  have hr : rk H = r := by
    rw [← X.property.2]
    funext v
    rw [rk,rk,show H v = _ from rfl,fieldImage_finrank]
  have e : rk (imageAt P ρ) = r := (imageAt_rank P hp j ρ).symm.trans rp
  obtain ⟨g,Y,Z,hy,hz⟩ := PacketChart.common K e hr
  have good (v) : Good (r v).toNat (P v).mulVecLin.range := by
    rw [← e,rk,imageAt,Int.toNat_natCast,Matrix.finrank_range_mulVecLin]
    exact good_of_rank_preserved j hj ρ (projector_rank _ (hp v) j ρ)
  have red (v) : Pair.extend ρ.toRingHom (P v).mulVecLin.range = (g.gauge v).plane (Y v) :=
    (extend_range ρ.toRingHom (P v)).trans (congrFun hy v).symm
  choose U hU _ using fun v => (g.gauge v).exists_lift_plane ρ _ (good v) (Y v) (red v)
  have eq (T : Type) [Field T] [Algebra K T] (f : R →ₐ[K] T) :
      g.evalAt U f = imageAt P f := by
    funext v
    rw [PacketChart.evalAt,PacketChart.packet,Gauge.plane_map,hU]
    exact extend_range f.toRingHom (P v)
  refine ⟨g,U,g.parameters Z c,eq L j,eq E ρ,?_⟩
  rw [g.recover_parameters (show preserved c (g.packet Z) from hz.symm ▸ keep),← ec]
  exact q.free.map (f := i) i.injective.injOn

end ThreePlane.Exchange.Branch
