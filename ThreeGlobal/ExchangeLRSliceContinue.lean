module

public import ThreeGlobal.ExchangeLRSliceSplit
public import ThreeGlobal.ExchangeLRTangentCoupled

/-! Continue every complementary pair locally, with uniqueness among all nearby Schubert solutions. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology
variable [Fintype ι] [Fintype κ] {G : κ → Mat n n} {b : κ → Fin k → ℕ}
    {p : Fin k → Fin n}

structure Sheet (i : Children F G a b m) where
  x : ℂ → Mat n k
  y : ℂ → Mat n k
  x0 : x 0 = i.2.1.val
  y0 : y 0 = i.2.2.val
  cx : ContinuousAt x 0
  cy : ContinuousAt y 0
  valid : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
    (x t).rank = k ∧ (y t).rank = k ∧ Graph t (x t) (y t) ∧
    cols (x t) ∈ planes (family F G t) (Sum.elim a b) m
  unique : ∀ᶠ z in 𝓝 ((0 : ℂ),i.2.1.val,i.2.2.val),
    Diag.Chart i.1.val z.2.1 → Diag.Chart i.1.val z.2.2 →
    Coupled i.1.val z.1 z.2.1 z.2.2 →
    cuts F a m (cols z.2.1) → cuts G b m (cols z.2.2) →
    z.2.1 = x z.1 ∧ z.2.2 = y z.1

theorem Setup.continue_pair (D : Setup F G a b m) (i : Children F G a b m) :
    Nonempty (Sheet i) := by
  have eq₁ := i.1.property.2
  have eq₂ := D.other i.1
  have h := i.1.property.1
  have X : Upper i.1.val i.2.1.val := i.2.1.property.1
  have Y : Lower i.1.val i.2.2.val := i.2.2.property.1
  have A := (sharp (b := .upper) D.s D.h h X i.2.1.property.2).2 eq₁.le
  have B := (sharp (b := .lower) D.t D.g h Y i.2.2.property.2).2 eq₂.le
  obtain ⟨x,y,x₀,y₀,cx,cy,good,one⟩ :=
    coupled_branch h D.s.strict D.t.strict D.h D.g (unit D.h) (unit D.g)
      (D.s.sum.trans eq₁.symm) (D.t.sum.trans eq₂.symm) X Y A B
  refine ⟨x,y,x₀,y₀,cx,cy,?_,?_⟩
  · filter_upwards [good] with t ht ne
    obtain ⟨hx,hy,c,fx,fy⟩ := ht
    have graph := (graph_iff ne hx hy).mpr c
    exact ⟨hx.rank,hy.rank,graph,(graph_mem ne hx.rank graph).mpr
      ⟨of_fits D.s D.h fx,of_fits D.t D.g fy⟩⟩
  have fx : ContinuousAt (fun z : ℂ × Mat n k × Mat n k => z.2.1)
      (0,i.2.1.val,i.2.2.val) := continuousAt_snd.fst
  have fy : ContinuousAt (fun z : ℂ × Mat n k × Mat n k => z.2.2)
      (0,i.2.1.val,i.2.2.val) := continuousAt_snd.snd
  filter_upwards [one,fx.eventually (near D.s D.h A),fy.eventually (near D.t D.g B)]
    with z hz h₁ h₂ hx hy c u v
  exact hz ⟨hx,hy,c,h₁ hx.rank u,h₂ hy.rank v⟩

end ThreePlane.Compute.LR.Slice
