module

public import ThreeGlobal.BranchArrowResidue
import Mathlib.Algebra.CharZero.Infinite

/-!
# Equality of mixed kernels at two swaps of one inertia element
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame ThreePlane.Cover
open Branch

variable {K L E Ω R ι : Type} [Field K] [Field L] [Field E] [Field Ω] [CommRing R]
  [Algebra K L] [Algebra K E] [Algebra K Ω] [Algebra K R]
  {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}
  [Fintype ι] [CharZero K]

theorem Problem.integral_pair_chart (q : Problem K ar r) (X Y : Fiber ar r)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (ρ : R →ₐ[K] Ω) [IsLocalHom ρ] :
    ∃ (g : PacketChart K r) (U V : g.Graphs R),
      g.packet (fun v => (U v).map j) = X.val ∧ g.packet (fun v => (V v).map j) = Y.val := by
  obtain ⟨a, A, hA⟩ := q.integral_chart X j hj hc ρ
  obtain ⟨b, B, hB⟩ := q.integral_chart Y j hj hc ρ
  choose G hG using fun v => exists_gauge K _ _
    (((a.gauge v).good (A v)).extend ρ.toRingHom)
    (((b.gauge v).good (B v)).extend ρ.toRingHom)
  let p := fun v => Classical.choice (hG v)
  choose U hU _ using fun v => (G v).exists_lift_plane ρ _ ((a.gauge v).good (A v))
    (p v).patch.X (p v).left.symm
  choose V hV _ using fun v => (G v).exists_lift_plane ρ _ ((b.gauge v).good (B v))
    ((p v).patch.X + (p v).patch.Y) (p v).right.symm
  refine ⟨⟨G⟩, U, V, Eq.trans ?_ hA, Eq.trans ?_ hB⟩
  · funext v
    change (G v).plane _ = (a.gauge v).plane _
    rw [Gauge.plane_map, Gauge.plane_map, hU]
  funext v
  change (G v).plane _ = (b.gauge v).plane _
  rw [Gauge.plane_map, Gauge.plane_map, hV]

variable [IsAlgClosed L] [IsAlgClosed Ω] [IsDomain R]

namespace PacketChart

variable (g : PacketChart K r)

theorem compare_swapped (q : Problem K ar r) (X : Fiber ar r)
    (f : fixing K ar) (ne : action K ar r f X ≠ X)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] Ω) (i : L →ₐ[K] Ω)
    (l : R → R) (hl : ∀ z, j (l z) = f.val (j z)) (el : ∀ z, ρ (l z) = ρ z)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar)
    {a : ι → Arrows n Ω} (ey : ρ ∘ x = entries a) (ht : (entryIdeal K (entries a)).height = 1)
    (U : g.Graphs R) (hU : g.packet (fun v => (U v).map j) = X.val) :
    ∃ (A B : g.Graphs L) (P : g.Graphs Ω), g.packet A = X.val ∧
      g.packet B = (action K ar r f X).val ∧
      preserved a (g.packet P) ∧ attained a (g.packet P) ≠ ⊤ ∧
      (entryIdeal K (g.parameters P a)).height ≤ 1 ∧
      entryIdeal K (g.mixedTuple (g.parameters A ar) (g.parameters B ar)) =
        entryIdeal K (g.parameters P a) := by
  let A : g.Graphs L := fun v => (U v).map j
  let V : g.Graphs R := fun v => (U v).map l
  let B : g.Graphs L := fun v => (V v).map j
  let P : g.Graphs Ω := fun v => (U v).map ρ
  have hV : g.packet B = (action K ar r f X).val := by
    rw [action_val, ← hU]
    funext v
    have e : B v = (A v).map f.val.toAlgHom := Matrix.ext fun _ _ => hl _
    change (g.gauge v).plane (B v) = conjugatePlane f.val ((g.gauge v).plane (A v))
    rw [e, Gauge.plane_map, conjugatePlane_eq_fieldImage]
    rfl
  have ev : (fun v => (V v).map ρ) = P := funext fun v => Matrix.ext fun _ _ => el _
  refine ⟨A, B, P, hU, hV, g.collision_critical q A B
    (hU.symm ▸ X.property.1) (hV.symm ▸ (action K ar r f X).property.1)
    (hU.symm ▸ X.property.2) (hV.symm ▸ (action K ar r f X).property.2) (fun h =>
      ne (Subtype.ext (hV.symm.trans (h.symm.trans hU)))) P ht j hj ρ i
    (g.ringParameters U x) (g.ringParameters V x) (g.ringParameters_map U x j ex)
    (g.ringParameters_map V x j ex) (g.ringParameters_map U x ρ ey) ?_ x ex ey⟩
  rw [g.ringParameters_map V x ρ ey, ev]

end PacketChart

theorem Problem.inertia_mixed_kernel (q : Problem K ar r) {f : fixing K ar}
    (hf : f ∈ arrowInertia K ar)
    (X Y : Fiber ar r) (hx : action K ar r f X ≠ X) (hy : action K ar r f Y ≠ Y) :
    ∃ (g : PacketChart K r) (A B C D : g.Graphs L),
      g.packet A = X.val ∧ g.packet B = (action K ar r f X).val ∧
      g.packet C = Y.val ∧ g.packet D = (action K ar r f Y).val ∧
      entryIdeal K (g.mixedTuple (g.parameters A ar) (g.parameters B ar)) =
        entryIdeal K (g.mixedTuple (g.parameters C ar) (g.parameters D ar)) := by
  obtain ⟨σ, hs, rfl⟩ := hf
  obtain ⟨T, _, _, _, _, E, _, _, j, w, x, hj, _, hc, ex, ht, lift⟩ := Branch.model hs
  obtain ⟨F, _, _, _, i, h, big⟩ := Branch.common_overfield K L E
  let ρ := h.comp w
  have : IsLocalHom ρ := by
    constructor
    intro z hz
    apply (isUnit_map_iff w z).mp
    exact isUnit_iff_ne_zero.mpr (fun e => hz.ne_zero
      ((congrArg h e).trans (map_zero h)))
  let a := unpack (ρ ∘ x)
  have ey : ρ ∘ x = entries a := (entries_unpack _).symm
  have ht' : (entryIdeal K (entries a)).height = 1 := by
    rw [← ey, show ρ ∘ x = h ∘ (w ∘ x) from rfl, entryIdeal_map, ht]
  choose l hl el using lift 1
  let f := restrictToArrows K ar σ
  have hl' (z) : j (l z) = f.val (j z) := by
    have e := hl z
    rw [pow_one] at e
    exact e
  have el' (z) : ρ (l z) = ρ z := congrArg h (el z)
  obtain ⟨g, U, V, hu, hv⟩ := q.integral_pair_chart X Y j hj hc ρ
  obtain ⟨A, B, P, hA, hB, hp, cp, dp, ep⟩ :=
    g.compare_swapped q X f hx j hj ρ i l hl' el' x ex ey ht' U hu
  obtain ⟨C, D, Q, hC, hD, hq, cq, dq, eq⟩ :=
    g.compare_swapped q Y f hy j hj ρ i l hl' el' x ex ey ht' V hv
  have ha : preserved ar (g.packet A) := hA.symm ▸ X.property.1
  have hi : AlgebraicIndependent K (g.recover (g.parameters A ar)) := by
    rw [g.recover_parameters ha]
    exact q.free
  exact ⟨g, A, B, C, D, hA, hB, hC, hD,
    ep.trans ((g.critical_kernel _ hi big ht' P Q hp hq cp cq dp dq).trans eq.symm)⟩

end ThreePlane.Exchange
