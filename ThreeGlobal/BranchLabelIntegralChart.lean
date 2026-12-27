module

public import ThreeGlobal.BranchLabelIntegralOverring
public import ThreeGlobal.BranchLabelChart
import all ThreeGlobal.ExchangeLocalChart
import all ThreeGlobal.BranchArrowPolynomial

/-!
# Integral graph and arrow coordinates in arbitrary block dimensions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine PacketChart

namespace Block.Chart

variable {K R L ι : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n} (g : Chart K d r)

/-- The three free blocks over the coefficient ring. -/
def freeParts (X : g.Graphs R) (M : Family d R) (b : ArmArrow ι n) :
    Blocks (g.gauge (armSource b)).vertex (g.gauge (armTarget b)).vertex R :=
  separate (X (armSource b)) (X (armTarget b))
    ((g.gauge (armSource b)).arrow (g.gauge (armTarget b)) (M b))

def fill (X : g.Graphs R) (M : Family d R) : g.Slot → R
  | .inl ⟨v,i,j⟩ => X v i j
  | .inr ⟨b,.inl (i,j)⟩ => (g.freeParts X M b).U i j
  | .inr ⟨b,.inr (.inl (i,j))⟩ => (g.freeParts X M b).W i j
  | .inr ⟨b,.inr (.inr (i,j))⟩ => (g.freeParts X M b).B i j

theorem fill_outer (f : R →ₐ[K] L) (X : g.Graphs R) (M : Family d R)
    {N : Family d L} {U : Subspaces d L} (stable : keeps N U)
    (hm : ∀ b, (M b).map f = N b)
    (planes : ∀ v, (g.gauge v).plane ((X v).map f) = U v) :
    g.outer (f ∘ g.fill X M) = N := by
  funext b
  let s := armSource b
  let t := armTarget b
  let a := g.gauge s
  let c := g.gauge t
  have hc := (a.carries_iff c (N b) ((X s).map f) ((X t).map f)).mp
    (by rw [show a.plane _ = _ from planes s,show c.plane _ = _ from planes t]; exact stable b)
  have eq : g.parts (f ∘ g.fill X M) b =
      split ((X s).map f) ((X t).map f) (a.arrow c (N b)) := by
    rw [← hm b,Gauge.arrow_map,← separate_map]
    rfl
  rw [outer,eq]
  change a.unarrow c (glue ((X s).map f) ((X t).map f)
    (split _ _ (a.arrow c (N b)))) = _
  rw [glue_split _ _ _ hc,Gauge.unarrow_arrow]

theorem integral_slots [Infinite K] {Ω : Type} [Field Ω] [Algebra K Ω]
    (f : R →ₐ[K] L) (hf : Function.Injective f) (cmp : Branch.Compares L f.toRingHom)
    (ρ : R →ₐ[K] Ω) [IsLocalHom ρ] {N : Family d L} {U : Subspaces d L}
    (stable : keeps N U) (mem : ∀ i, values N i ∈ Set.range f) :
    ∃ (c : Chart K d (ranks U)) (x : c.Slot → R), c.outer (f ∘ x) = N ∧
      ∀ v, (c.gauge v).plane (c.gr (f ∘ x) v) = U v := by
  obtain ⟨a,Y,hY⟩ := exists_chart K U
  choose b Z hz using fun v => Branch.integral_graph f hf cmp ρ (a.gauge v) (Y v)
    (fun _ _ => IsAlgebraic.of_finite L _)
  let c : Chart K d (ranks U) := ⟨b⟩
  have planes (v) : (c.gauge v).plane ((Z v).map f) = U v :=
    (hz v).trans (congrFun hY v)
  choose m hm using mem
  let M : Family d R := fun b => Matrix.of fun i j => m ⟨b,i,j⟩
  have eq (b) : (M b).map f = N b := Matrix.ext fun i j => hm ⟨b,i,j⟩
  exact ⟨c,c.fill Z M,c.fill_outer f Z M stable eq planes,planes⟩

end Block.Chart

end ThreePlane.Exchange
