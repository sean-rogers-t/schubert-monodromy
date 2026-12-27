module

public import ThreeGlobal.BranchRankProjector

/-!
# Transporting the full graph difference to the special tangent space

The mixed parameters have the same ideal as the special incidence point.
A field embedding therefore identifies the mixed arrows with the special
arrows and the first graph with the common special graph. Under this
embedding the full projector difference becomes a tangent, without taking
a limit of individual minors.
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

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E] [IsDomain R]

theorem transport (d : Duo f j ρ X) (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    ∃ l : L →ₐ[K] E,
      (∀ v, (d.U v).map (l.comp j) = (d.U v).map ρ) ∧
      (fun v => (d.diff v).map (l.comp j)) ∈ tangents a d.special := by
  let U := fun v => (d.U v).map j
  let V := fun v => (d.V v).map j
  let P := fun v => (d.U v).map ρ
  have e : ρ ∘ d.g.ringParameters d.V x = d.g.parameters P a := by
    rw [d.g.ringParameters_map d.V x ρ ey,funext d.same]
  have hU : preserved ar (d.g.evalAt d.U j) := d.first.symm ▸ X.property.1
  have hV : preserved ar (d.g.evalAt d.V j) := d.second.symm ▸ (action K ar r f X).property.1
  have hu := (congrArg rk d.first).trans X.property.2
  have hv := (congrArg rk d.second).trans (action K ar r f X).property.2
  have ne : d.g.packet U ≠ d.g.packet V := fun he =>
    moved (Subtype.ext (d.second.symm.trans (he.symm.trans d.first)))
  obtain ⟨keep,_,_,ker⟩ := d.g.collision_critical q U V hU hV hu hv ne P ht j hj ρ i
    (d.g.ringParameters d.U x) (d.g.ringParameters d.V x) (d.g.ringParameters_map d.U x j ex)
    (d.g.ringParameters_map d.V x j ex) (d.g.ringParameters_map d.U x ρ ey) e x ex ey
  obtain ⟨σ,hσ⟩ := Moving.move_tuple_of_ker ((entryIdeal_map _ i).trans ker)
  let l := σ.toAlgHom.comp i
  let b := unpack (l ∘ entries ar)
  have eb : l ∘ entries ar = entries b := (entries_unpack _).symm
  let F (A : d.g.Graphs L) : d.g.Graphs E := fun v => (A v).map l
  have hF (A : d.g.Graphs L) : l ∘ d.g.parameters A ar = d.g.parameters (F A) b :=
    d.g.ringParameters_map A (entries ar) l eb
  have kept (A : d.g.Graphs L) (h : preserved ar (d.g.packet A)) :
      preserved b (d.g.packet (F A)) := by
    apply d.g.keep_of_recover
    rw [← hF,d.g.recover_map,d.g.recover_parameters h,eb]
  have fixed : F U = P :=
    funext fun v => Matrix.ext fun t k => hσ (.inl ⟨v,t,k⟩)
  have mixed : l ∘ d.g.mixedTuple (d.g.parameters U ar) (d.g.parameters V ar) =
      d.g.parameters P a := funext hσ
  have hu' := kept U hU
  rw [d.g.mixed_map,hF,hF,fixed] at mixed
  rw [fixed] at hu'
  have twin := (d.g.twin P (F V) hu' (kept V hV) keep mixed).1
  have diffEq : (fun v => (d.diff v).map (l.comp j)) =
      d.g.graphProjection (F V) - d.g.graphProjection P := by
    rw [d.g.graphProjection_eq,d.g.graphProjection_eq,← fixed]
    funext v
    rw [diff,Matrix.map_sub _ (map_sub (l.comp j)),PacketChart.proj_map,PacketChart.proj_map]
    rfl
  refine ⟨l,fun v => congrFun fixed v,?_⟩
  rw [diffEq]
  exact fun e _ => twin.tangent e

end Branch.Duo
end ThreePlane.Exchange
