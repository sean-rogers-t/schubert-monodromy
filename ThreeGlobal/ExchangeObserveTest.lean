module

public import ThreeGlobal.ExchangeObserveOrbit
public import ThreeGlobal.ExchangeGaugeDepend

/-!
# The coefficient observation and its actual directional test
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ}

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

open Branch MvPolynomial ThreePlane.Cover

/-- A point of the mixed divisor with its full ideal of relations.
The opposite block is kept in the order specified by `e`. -/
structure MixedAt (e : J ≃ Block.Index a ⊕ T) (p : MvPolynomial J K)
    (M : Family a L) (y : T → L) : Prop where
  relation : entryIdeal K (Sum.elim (values M) y ∘ e) = Ideal.span {p}
  first : ∃ i, e.symm (.inl i) ∈ p.vars
  last : ∃ i, e.symm (.inr i) ∈ p.vars

namespace MixedAt

variable {y : T → L} (m : MixedAt e p M y)
include m

theorem root : eval y (plug K e (values M) p) = 0 := by
  rw [eval_plug]
  change p ∈ entryIdeal K (Sum.elim (values M) y ∘ e)
  rw [m.relation, Ideal.mem_span_singleton]

variable [CharZero K]

theorem nonzero : plug K e (values M) p ≠ 0 := by
  obtain ⟨i,h⟩ := m.last
  have nz : eval y (pderiv i (plug K e (values M) p)) ≠ 0 := by
    rw [deriv_plug,eval_plug]
    exact Incidence.partial_ne m.relation h
  exact fun z => nz (by rw [z,map_zero,map_zero])

variable [Fintype ι] [Fintype J] [Infinite L] (h : Covariant L e p σ)

/-- A nonzero linear test in the tested block at the prescribed root. -/
def gradient : Gradient (characterWeight σ) M where
  test := reading e p M y
  orbit := h.orbit m.nonzero m.root
  extension _ k _ z := by
    apply reading.vanish
    intro t
    rw [h.split k (z.along t),m.root]
  varies := by
    obtain ⟨i,hi⟩ := m.first
    exact reading.varies ⟨i,Incidence.partial_ne m.relation hi⟩

/-- Observe the entire polynomial. Acceptance is vanishing at the
specified root, including when the new polynomial is zero. -/
def observation : Observation (m.gradient h) where
  Target := MvPolynomial T L
  eval N := plug K e (values N) p
  accepts Q := eval y Q = 0
  split _ _ k _ z := h.split k z
  test _ v := reading.vanish v

theorem on_first {r : VectorZ ι n} (dep : Depends e true p r) :
    (m.observation h).OnFirst r := by
  intro N I eq k rank W w
  exact dep.accepted m.nonzero m.root (N := N) eq k rank (W := W) w

theorem on_last {r : VectorZ ι n} (dep : Depends e false p r) :
    (m.observation h).OnLast r := by
  intro N I eq k rank W w
  exact dep.accepted m.nonzero m.root (N := N) eq k rank (W := W) w

end MixedAt

end ThreePlane.Exchange.Obstruction
