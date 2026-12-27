module

public import ThreeGlobal.ExchangeGaugeGeneric
import Mathlib.Algebra.CharZero.Infinite

/-!
# A single chart for ordinary sheets and moving pairs

An ordinary graph is free over the constants. A collision graph is
free even over its two diagonal blocks. Thus an arbitrarily prescribed
constant chart works in both situations. On the branch it suffices to
lift the two graph presentations from their common special packet.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}

namespace PacketChart

variable {g : PacketChart K r} {X : g.Graphs L} (u : PacketChart K r)

theorem move_graph [Infinite K] (hi : AlgebraicIndependent K (g.planeEntries X)) :
    ∃ Y : u.Graphs L, u.packet Y = g.packet X := by
  have single (v : ArmVertex ι n) :
      AlgebraicIndependent K (fun i : g.Cod v × g.Dom v => X v i.1 i.2) :=
    hi.comp (fun i => ⟨v,i⟩) (by intro x y e; cases e; rfl)
  choose Y hY using fun v => (g.gauge v).reframe_of_free (u.gauge v) (X := X v) (single v)
  exact ⟨Y,funext hY⟩

theorem ordinary_coordinates [Fintype ι] [Infinite K] (q : Problem K ar r)
    (H : Fiber ar r) : ∃ Y : u.Graphs L, u.packet Y = H.val := by
  obtain ⟨g,X,_,hx,_⟩ := PacketChart.common K H.property.2 H.property.2
  obtain ⟨Y,hy⟩ := u.move_graph (g := g) (X := X)
    ((g.marks_free q hx).comp Sum.inr Sum.inr_injective)
  exact ⟨Y,hy.trans hx⟩

theorem DivisorAt.free_graph (D : g.DivisorAt X ar b) :
    AlgebraicIndependent K (g.planeEntries X) := by
  let i : g.Planes → ↥(g.diagonalᶜ) := fun x => ⟨.inl x,fun h => h⟩
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj (congrArg Subtype.val e)
  exact (D.free.comp i inj).restrictScalars (algebraMap K (coordField K (g.labels X ar))).injective

variable {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} [IsLocalHom ρ]

theorem lift_to_chart (T : g.Graphs R) (j : R →ₐ[K] L)
    {Y : u.Graphs E} (hy : u.packet Y = g.evalAt T ρ) :
    ∃ U : u.Graphs R, u.evalAt U j = g.evalAt T j ∧ ∀ v, (U v).map ρ = Y v := by
  choose U hU hY using fun v => (u.gauge v).exists_lift_plane ρ _ ((g.gauge v).good (T v))
    (Y v) (((g.gauge v).plane_map (T v) ρ).symm.trans (congrFun hy v).symm)
  refine ⟨U,?_,hY⟩
  funext v
  change (u.gauge v).plane _ = (g.gauge v).plane _
  rw [Gauge.plane_map,Gauge.plane_map,hU]

end PacketChart

namespace Branch.Duo

variable {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} [IsLocalHom ρ]
    {f : fixing K ar} {H : Fiber ar r} (d : Duo f j ρ H) (u : PacketChart K r)

theorem reframe [Infinite K]
    (D : d.g.DivisorAt (fun v => (d.U v).map ρ) a b) :
    ∃ U V : u.Graphs R, u.evalAt U j = H.val ∧ u.evalAt V j = (action K ar r f H).val ∧
      ∀ v, (V v).map ρ = (U v).map ρ := by
  obtain ⟨Y,hy⟩ := PacketChart.move_graph u (g := d.g) (X := fun v => (d.U v).map ρ) D.free_graph
  obtain ⟨U,hu,su⟩ := PacketChart.lift_to_chart (g := d.g) u d.U j (ρ := ρ) hy
  have hv : u.packet Y = d.g.evalAt d.V ρ := hy.trans (congrArg d.g.packet (funext d.same).symm)
  obtain ⟨V,hv',sv⟩ := PacketChart.lift_to_chart (g := d.g) u d.V j (ρ := ρ) hv
  exact ⟨U,V,hu.trans d.first,hv'.trans d.second,fun v => (sv v).trans (su v).symm⟩

include d in
theorem common_terms [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]
    (q : Problem K ar r) (moved : action K ar r f H ≠ H)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    ∃ U V : u.Graphs R, u.evalAt U j = H.val ∧ u.evalAt V j = (action K ar r f H).val ∧
      ∀ v, (V v).map ρ = (U v).map ρ := by
  exact d.reframe u (d.rank_divisor q moved hj i x ex ey ht)

end Branch.Duo
end ThreePlane.Exchange
