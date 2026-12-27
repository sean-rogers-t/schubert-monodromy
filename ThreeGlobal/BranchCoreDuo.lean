module

public import ThreeGlobal.BranchCoreComparison
public import ThreeGlobal.BranchArrowSignChart

/-!
# Integral charts for two sheets interchanged by an inertia element
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}


open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

/-- Two integral graphs for the two sheets, specializing to the same graph. -/
structure Duo (f : fixing K ar) (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) (X : Fiber ar r) where
  g : PacketChart K r
  U : g.Graphs R
  V : g.Graphs R
  first : g.evalAt U j = X.val
  second : g.evalAt V j = (action K ar r f X).val
  same : ∀ v, (V v).map ρ = (U v).map ρ

namespace Duo

def special (d : Duo f j ρ X) : Packet ι n E := d.g.evalAt d.U ρ

def rev (d : Duo f j ρ X) (invol : Function.Involutive (action K ar r f)) :
    Duo f j ρ (action K ar r f X) :=
  ⟨d.g,d.V,d.U,d.second,by rw [invol X]; exact d.first,fun v => (d.same v).symm⟩

@[simp] theorem rev_special (d : Duo f j ρ X) (invol : Function.Involutive (action K ar r f)) :
    (d.rev invol).special = d.special := by
  unfold special rev PacketChart.evalAt
  exact congrArg _ (funext d.same)

/-- All normalized graphs for one packet have identical specializations. -/
theorem special_eq (d e : Duo f j ρ X) (hj : Function.Injective j) : d.special = e.special :=
  PacketChart.specialize_eq d.U e.U j hj ρ (d.first.trans e.first.symm)

theorem rank (d : Duo f j ρ X) : rk d.special = r :=
  (PacketChart.static_rank d.U j ρ).symm.trans
    ((congrArg rk d.first).trans X.property.2)

variable [CharZero K] [Fintype ι] [IsAlgClosed L] [IsAlgClosed E] [IsDomain R]

omit [IsAlgClosed L] [IsAlgClosed E] [IsDomain R] in
theorem exists_duo (q : Problem K ar r) (X : Fiber ar r) (j : R →ₐ[K] L)
    (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (l : R → R) (hl : ∀ z, j (l z) = f.val (j z)) (el : ∀ z, ρ (l z) = ρ z) :
    Nonempty (Duo f j ρ X) := by
  obtain ⟨g,U,hU⟩ := q.integral_chart X j hj hc ρ
  let V : g.Graphs R := fun v => (U v).map l
  refine ⟨⟨g,U,V,hU,?_,fun _ => Matrix.ext fun _ _ => el _⟩⟩
  rw [action_val, ← hU]
  funext v
  have e : (V v).map j = ((U v).map j).map f.val.toAlgHom := Matrix.ext fun _ _ => hl _
  change (g.gauge v).plane ((V v).map j) =
    conjugatePlane f.val ((g.gauge v).plane ((U v).map j))
  rw [e, Gauge.plane_map, conjugatePlane_eq_fieldImage]
  rfl

theorem fold (d : Duo f j ρ X) (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    Balanced a d.special ∧ attained a d.special ≠ ⊤ ∧
    ∃ Z : Changes ι n E,
      (∀ b, deltaAt a Z b ∈ stable (d.special (armSource b)) (d.special (armTarget b))) ∧
      (fun b => Z (armTarget b) * deltaAt a Z b) ∉ attained a d.special := by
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
  obtain ⟨hp,crit,_⟩ := d.g.collision_critical q U V hU hV hu hv ne P ht j hj ρ i
    (d.g.ringParameters d.U x) (d.g.ringParameters d.V x) (d.g.ringParameters_map d.U x j ex)
    (d.g.ringParameters_map d.V x j ex) (d.g.ringParameters_map d.U x ρ ey) e x ex ey
  exact ⟨⟨hp,by rw [d.rank,q.zero]⟩,crit,d.g.collision_obstruction q U V hU hV hu hv ne P ht j hj ρ i
    (d.g.ringParameters d.U x) (d.g.ringParameters d.V x) (d.g.ringParameters_map d.U x j ex)
    (d.g.ringParameters_map d.V x j ex) (d.g.ringParameters_map d.U x ρ ey) e x ex ey⟩

end Duo

end Branch

end ThreePlane.Exchange
