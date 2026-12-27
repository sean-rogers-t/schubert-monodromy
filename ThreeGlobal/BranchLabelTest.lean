module

public import ThreeGlobal.BranchLabelFamily

/-!
# Perpendicularity can be tested on the four diagonal pairs
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


open Obstruction

theorem size_sum : asInt d = asInt (g.size true) + asInt (g.size false) := by
  funext v
  let a := g.gauge v
  have h := (Matrix.rank_mul_le_right a.front a.back).trans
    (Matrix.rank_le_card_height a.back)
  have k := (Matrix.rank_mul_le_right a.back a.front).trans
    (Matrix.rank_le_card_height a.front)
  rw [a.fb,Matrix.rank_one,Fintype.card_fin] at h
  rw [a.bf,Matrix.rank_one,Fintype.card_fin] at k
  have he := le_antisymm h k
  rw [Fintype.card_sum] at he
  simp only [Pi.add_apply,asInt,← Nat.cast_add]
  exact congrArg Nat.cast he.symm

variable [Fintype ι] {d' : ArmVertex ι n → ℕ} {r' : VectorZ ι n}
    (h : Chart K d' r')

theorem test_right (x : g.Slot → L) (N : Family d' L)
    (e : ∀ i, euler (asInt d') (asInt (g.size i)) = 0) :
    Perp N (g.outer x) ↔ ∀ i, Perp N (g.family x i) := by
  constructor
  · intro p i
    have q := p.on_right (g.sequence x) (e true) (e false)
    rw [seq_sub,seq_quot] at q
    cases i
    · exact q.2
    exact q.1
  intro p
  apply (g.sequence x).right
  · rw [g.size_sum,add_right,e,e,add_zero]
  · rw [seq_sub]
    exact p true
  rw [seq_quot]
  exact p false

theorem test_left (x : g.Slot → L) (N : Family d' L)
    (e : ∀ i, euler (asInt (g.size i)) (asInt d') = 0) :
    Perp (g.outer x) N ↔ ∀ i, Perp (g.family x i) N := by
  constructor
  · intro p i
    have q := p.on_left (g.sequence x) (e true) (e false)
    rw [seq_sub,seq_quot] at q
    cases i
    · exact q.2
    exact q.1
  intro p
  apply (g.sequence x).left
  · rw [g.size_sum,add_left,e,e,add_zero]
  · rw [seq_sub]
    exact p true
  rw [seq_quot]
  exact p false

/-- Euler-zero table of the two chosen cuts. -/
def Orthogonal : Prop :=
  ∀ i k, euler (asInt (g.size i)) (asInt (h.size k)) = 0

theorem test (x : g.Slot → L) (y : h.Slot → L) (e : g.Orthogonal h) :
    Perp (g.outer x) (h.outer y) ↔ ∀ i k, Perp (g.family x i) (h.family y k) := by
  have l (i) : euler (asInt (g.size i)) (asInt d') = 0 := by
    rw [h.size_sum,add_right,e i,e i,add_zero]
  rw [g.test_left _ _ l]
  exact forall_congr' (fun i => h.test_right y (g.family x i) (e i))

def two (x : g.Slot ⊕ h.Slot → L) (i k : Bool) :=
  Sum.elim (values (g.family (x ∘ Sum.inl) i)) (values (h.family (x ∘ Sum.inr) k))

omit [Field L] [Algebra K L] [Fintype ι] in
theorem two_eq (x : g.Slot ⊕ h.Slot → L) (i k : Bool) :
    g.two h x i k = x ∘ Sum.map (g.pick i) (h.pick k) := by
  funext z
  cases z <;> rfl

omit [Fintype ι] in
theorem two_generic {x : g.Slot ⊕ h.Slot → L} (ind : AlgebraicIndependent K x) (i k : Bool) :
    AlgebraicIndependent K (g.two h x i k) := by
  rw [two_eq]
  exact ind.comp _ (Sum.map_injective.mpr ⟨g.pick_injective i,h.pick_injective k⟩)

end Block.Chart

end ThreePlane.Exchange
