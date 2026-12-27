module

public import ThreeGlobal.BranchForgetPoly
public import ThreeGlobal.BranchArrowResidue
import Schubert.DetectTranscendence

/-!
# Algebraicity of a rigid marked packet

A vertical derivation of the ambient field gives a tangent to the
marked packet. At a rigid packet there is no such tangent, so every
entry of the graph matrices is algebraic over the arrow field. This
argument applies at nongeneric specializations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {r : VectorZ ι n} {ar : ι → Arrows n L} {H : Packet ι n L}

theorem HomZero.constant (h : HomZero ar ⊥ H H ⊤) (hp : preserved ar H)
    (D : Derivation K L L) (hd : ∀ i, D (entries ar i) = 0) :
    ∀ v x, x ∈ H v → D ∘ x ∈ H v := by
  choose X hx using fun v => one_velocity D (H v)
  have hz := h X (by
    intro v x e
    change x = 0 at e
    rw [e, Matrix.mulVec_zero]
    exact Submodule.zero_mem _) (fun _ _ _ => Submodule.mem_top) (by
      intro b
      have hm : (matrixOf ar b).map D = 0 := Matrix.ext fun i j => hd ⟨b,i,j⟩
      have u := arrow_velocity (hx _) (hx _) (hp b)
      rw [hm, zero_sub] at u
      exact (Submodule.neg_mem_iff _).mp u)
  intro v x hv
  simpa only [sub_add_cancel] using (H v).add_mem (hx v x hv) (hz v x hv)

namespace PacketChart

private theorem graph_constant {m k : ℕ} (a : Gauge K m k)
    (Z : Matrix a.vertex.Cod a.vertex.Dom L)
    (D : Derivation K L L) (hc : ∀ x ∈ a.plane Z, D ∘ x ∈ a.plane Z) :
    ∀ i j, D (Z i j) = 0 := by
  intro i j
  let u : a.vertex.Dom → L := Pi.single j 1
  let v : a.vertex.Amb → L := Sum.elim u (Z *ᵥ u)
  have hv : a.ofChart L *ᵥ v ∈ a.plane Z :=
    (a.of_mem_iff _ _).mpr ((graph_mem_iff _ _ _).mpr rfl)
  have h := hc _ hv
  have e : D ∘ (a.ofChart L *ᵥ v) = a.ofChart L *ᵥ (D ∘ v) := by
    funext r
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, Gauge.ofChart,
      Matrix.map_apply, Derivation.leibniz, D.map_algebraMap, mul_zero, add_zero, smul_eq_mul]
  have ev : D ∘ v = Sum.elim (0 : a.vertex.Dom → L) (D ∘ (Z *ᵥ u)) := by
    funext r
    rcases r with r | r
    · change D (u r) = 0
      by_cases h : r = j <;> simp [u, h]
    rfl
  rw [e, a.of_mem_iff, ev, graph_mem_iff, Matrix.mulVec_zero] at h
  simpa [u] using congrFun h i

variable (g : PacketChart K r)

theorem algebraic_graph_of_rigid [CharZero K] (Z : g.Graphs L)
    (hp : preserved ar (g.packet Z)) (h : HomZero ar ⊥ (g.packet Z) (g.packet Z) ⊤) :
    ∀ v i j, IsAlgebraic (coordField K (entries ar)) (Z v i j) := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  intro v i j
  by_contra hn
  obtain ⟨D, hd⟩ := Schubert.Derivative.detect_transcendence _ hn
  have hc := h.constant hp (D.restrictScalars K) (fun t =>
    D.map_algebraMap (fieldEntries K (entries ar) t))
  exact one_ne_zero (hd.symm.trans (graph_constant (g.gauge v) (Z v)
    (D.restrictScalars K) (hc v) i j))

theorem algebraic_parameters_of_rigid [CharZero K] (Z : g.Graphs L)
    (hp : preserved ar (g.packet Z)) (h : HomZero ar ⊥ (g.packet Z) (g.packet Z) ⊤) :
    ∀ i, IsAlgebraic (coordField K (entries ar)) (g.parameters Z ar i) := by
  let F := coordField K (entries ar)
  let A := algebraicClosure F L
  let f := A.val.restrictScalars K
  let x : Entry ι n → A := algebraMap F A ∘ fieldEntries K (entries ar)
  let U : g.Graphs A := fun v => Matrix.of fun i j =>
    ⟨Z v i j, mem_algebraicClosure_iff.mpr (g.algebraic_graph_of_rigid Z hp h v i j)⟩
  have e : f ∘ g.ringParameters U x = g.parameters Z ar :=
    g.ringParameters_map U x f rfl
  rw [← e]
  exact fun i => mem_algebraicClosure_iff.mp (g.ringParameters U x i).property

theorem split_glue {i j : Vertex} (X : Matrix i.Cod i.Dom L) (Y : Matrix j.Cod j.Dom L)
    (u : Blocks i j L) : split X Y (glue X Y u) = u := by
  change Blocks.mk u.B (u.U - u.B * X + u.B * X) (u.W + Y * u.B - Y * u.B) = u
  rw [sub_add_cancel, add_sub_cancel_right]

theorem parameters_recover {t : g.Slot → L} (e : g.recover t = entries ar) :
    g.parameters (g.graphs t) ar = t := by
  have hb (b) : g.blocks (g.graphs t) ar b = g.freeBlocks t b := by
    let i := g.gauge (armSource b)
    let j := g.gauge (armTarget b)
    let Z := glue (g.graphs t (armSource b)) (g.graphs t (armTarget b)) (g.freeBlocks t b)
    have em : i.unarrow j Z = matrixOf ar b :=
      Matrix.ext fun u v => congrFun e ⟨b, u, v⟩
    rw [blocks, ← em, Gauge.arrow_unarrow]
    exact split_glue _ _ _
  funext k
  rcases k with _ | ⟨b, ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩
  · rfl
  · exact congrArg (fun u => u.U i j) (hb b)
  · exact congrArg (fun u => u.W i j) (hb b)
  exact congrArg (fun u => u.B i j) (hb b)

theorem preserved_recover {t : g.Slot → L} (e : g.recover t = entries ar) :
    preserved ar (g.packet (g.graphs t)) := by
  apply g.keep_of_recover
  rwa [g.parameters_recover e]

theorem height_recover [Fintype ι] [CharZero K] (hr : 0 ≤ r)
    (he : euler r (dims ι n - r) = 0) {t : g.Slot → L}
    (ht : (entryIdeal K t).height = 1) (e : g.recover t = entries ar)
    (h : HomZero ar ⊥ (g.packet (g.graphs t)) (g.packet (g.graphs t)) ⊤) :
    (entryIdeal K (entries ar)).height = 1 := by
  have card : Nat.card g.Slot = Nat.card (Entry ι n) := by
    have hc := g.card_slot hr
    rw [he, add_zero] at hc
    exact Int.ofNat_injective hc
  have ha := g.algebraic_parameters_of_rigid _ (g.preserved_recover e) h
  rw [g.parameters_recover e] at ha
  have eq := (g.polyRecover_eval t).trans e
  rw [← eq] at ha ⊢
  exact height_poly ht card g.polyRecover ha

theorem rk_graph (hr : 0 ≤ r) (Z : g.Graphs L) : rk (g.packet Z) = r := by
  rw [← g.rank_inside]
  funext v
  change (Fintype.card (g.Dom v) : ℤ) = r v
  rw [show Fintype.card (g.Dom v) = (r v).toNat from (g.gauge v).size,
    Int.toNat_of_nonneg (hr v)]

theorem balanced_recover [Fintype ι] (hr : 0 ≤ r)
    (he : euler r (dims ι n - r) = 0) {t : g.Slot → L} (e : g.recover t = entries ar) :
    Balanced ar (g.packet (g.graphs t)) :=
  ⟨g.preserved_recover e, by rw [g.rk_graph hr, he]⟩

end PacketChart

end ThreePlane.Exchange
