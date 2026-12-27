module

public import ThreeGlobal.ExchangeLocalCuts
public import ThreeGlobal.ExchangeGeneric
import Mathlib.Algebra.CharZero.Infinite

/-!
# Separating the actions on the two types of cut

Use a chart at H to divide the independent parameters into the restriction
entries and everything else. A field automorphism acting only on the first
side then moves the balanced cuts in H while fixing every balanced cut in
the quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {r : VectorZ ι n}

/-- The field-theoretic separation property for two disjoint parameter sets. -/
def Separates (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ {A B : Type} [Finite A] [Finite B] {x : A → L} {y : B → L},
    AlgebraicIndependent K (Sum.elim x y) → ∀ σ : L ≃ₐ[K] L, (∀ i, σ (x i) = x i) →
      ∃ τ : L ≃ₐ[K] L,
        (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range x)) z → τ z = σ z) ∧
        (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range y)) z → τ z = z)

private theorem algebraic_mono {R S : Subalgebra K L} (h : R ≤ S) {z : L}
    (hz : IsAlgebraic R z) : IsAlgebraic S z := by
  let : Algebra R S := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' rfl
  exact hz.extendScalars (Subalgebra.inclusion_injective h)

private theorem algebraic_entry {A : Type} (x : A → L) (i : A) :
    IsAlgebraic (Algebra.adjoin K (Set.range x)) (x i) :=
  isAlgebraic_algebraMap (A := L)
    (⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : Algebra.adjoin K (Set.range x))

private theorem separate_coordinates {A B C : Type} [Finite C] (sep : Separates K L)
    {x : C → L} (hi : AlgebraicIndependent K x)
    (a : A → C) (b : B → C) (h : ∀ i j, a i ≠ b j)
    (σ : L ≃ₐ[K] L) (hσ : ∀ t, σ (x t) = x t) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (x t) = x t) ∧
      (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (x ∘ a))) z → τ z = σ z) ∧
      (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (x ∘ b))) z → τ z = z) := by
  classical
  let p := fun c => c ∈ Set.range a
  let u := fun i : {c // p c} => x i.val
  let v := fun j : {c // ¬p c} => x j.val
  let e := Equiv.sumCompl p
  have he : Sum.elim u v = x ∘ e := by
    funext t
    cases t <;> rfl
  have huv : AlgebraicIndependent K (Sum.elim u v) := he.symm ▸ hi.comp e e.injective
  obtain ⟨τ, hu, hv⟩ := sep huv σ (fun i => hσ i.val)
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : p t
    · exact (hu _ (algebraic_entry u ⟨t,ht⟩)).trans (hσ t)
    · exact hv _ (algebraic_entry v ⟨t,ht⟩)
  · intro z hz
    apply hu z (algebraic_mono (Algebra.adjoin_mono ?_) hz)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨a i,Set.mem_range_self i⟩,rfl⟩
  · intro z hz
    apply hv z (algebraic_mono (Algebra.adjoin_mono ?_) hz)
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨b j,fun ⟨i,e⟩ => h i j e⟩,rfl⟩

namespace PacketChart

variable (g : PacketChart K r)

def inSlot (t : Block.Index g.inside) : g.Slot :=
  .inr ⟨t.1, .inl (g.inIndex (armTarget t.1) t.2.1, g.inIndex (armSource t.1) t.2.2)⟩

def outSlot (t : Block.Index g.outside) : g.Slot :=
  .inr ⟨t.1, .inr (.inl (g.outIndex (armTarget t.1) t.2.1,
    g.outIndex (armSource t.1) t.2.2))⟩

theorem inSlot_injective : Function.Injective g.inSlot := by
  rintro ⟨b,i,j⟩ ⟨c,k,l⟩ he
  have hbc : b = c := congrArg Sigma.fst (Sum.inr.inj he)
  subst c
  simpa [inSlot] using he

theorem outSlot_injective : Function.Injective g.outSlot := by
  rintro ⟨b,i,j⟩ ⟨c,k,l⟩ he
  have hbc : b = c := congrArg Sigma.fst (Sum.inr.inj he)
  subst c
  simpa [outSlot] using he

theorem slots_disjoint (i : Block.Index g.inside) (j : Block.Index g.outside) :
    g.inSlot i ≠ g.outSlot j := by
  rcases i with ⟨b,i,u⟩
  rcases j with ⟨c,k,l⟩
  intro he
  have hbc : b = c := congrArg Sigma.fst (Sum.inr.inj he)
  subst c
  simp [inSlot, outSlot] at he

end PacketChart

namespace PacketChart

variable [Infinite K] [Fintype ι] (g : PacketChart K r) {X : g.Graphs L} {ar : ι → Arrows n L}

omit [Infinite K] in
private theorem independent_blocks (sep : Separates K L)
    (hx : AlgebraicIndependent K (g.parameters X ar)) (σ : L ≃ₐ[K] L)
    (hfix : ∀ t, σ (g.parameters X ar t) = g.parameters X ar t) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (g.parameters X ar t) = g.parameters X ar t) ∧
      (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (Block.values
        (g.restriction X ar)))) z → τ z = σ z) ∧
      (∀ z, IsAlgebraic (Algebra.adjoin K (Set.range (Block.values
        (g.quotient X ar)))) z → τ z = z) := by
  exact separate_coordinates sep hx g.inSlot g.outSlot g.slots_disjoint σ hfix

private theorem supported (sep : Separates K L)
    (hx : AlgebraicIndependent K (g.parameters X ar)) (hp : preserved ar (g.packet X))
    (σ : L ≃ₐ[K] L) (ha : ∀ t, σ (entries ar t) = entries ar t)
    (hs : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (entries ar t) = entries ar t) ∧
      (∀ v, conjugatePlane τ (g.packet X v) = g.packet X v) ∧
      (∀ I : Packet ι n L, preserved ar I → I ≤ g.packet X →
        euler (rk I) (rk (g.packet X) - rk I) = 0 →
        ∀ v, conjugatePlane τ (I v) = conjugatePlane σ (I v)) ∧
      (∀ J : Packet ι n L, preserved ar J → g.packet X ≤ J →
        euler (rk J - rk (g.packet X)) (dims ι n - rk J) = 0 →
        ∀ v, conjugatePlane τ (J v) = J v) := by
  have hu : AlgebraicIndependent K (Block.values (g.restriction X ar)) :=
    hx.comp g.inSlot g.inSlot_injective
  have hw : AlgebraicIndependent K (Block.values (g.quotient X ar)) :=
    hx.comp g.outSlot g.outSlot_injective
  obtain ⟨τ, ht, tu, tw⟩ := g.independent_blocks sep hx σ (g.fixed_parameters σ ha hs)
  have e : τ ∘ g.parameters X ar = g.parameters X ar := funext ht
  have hτ : ∀ v, conjugatePlane τ (g.packet X v) = g.packet X v := by
    intro v
    rw [← g.packet_parameters X ar, g.packet_map, e]
  refine ⟨τ, ?_, hτ, fun _ => g.agree_below hp hu σ τ hs hτ tu, ?_⟩
  · have f := g.recover_map (g.parameters X ar) τ.toAlgHom
    change g.recover (τ ∘ g.parameters X ar) = τ ∘ g.recover (g.parameters X ar) at f
    rw [e, g.recover_parameters hp] at f
    exact fun t => congrFun f.symm t
  · intro J hJ hj he v
    have h₁ : ∀ v, conjugatePlane (1 : L ≃ₐ[K] L) (g.packet X v) = g.packet X v :=
      fun _ => conjugatePlane_one K _
    exact (g.agree_above hp hw 1 τ h₁ hτ tw hJ hj he v).trans (conjugatePlane_one K _)

end PacketChart

variable [CharZero K] [Fintype ι] {ar : ι → Arrows n L} {H : Packet ι n L}

/-- Separate the two actions at a balanced packet, given separation
for independent tuples over the base field. -/
theorem supported_cuts_of (sep : Separates K L) (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar H) (σ : L ≃ₐ[K] L)
    (ha : ∀ t, σ (entries ar t) = entries ar t)
    (hσ : ∀ v, conjugatePlane σ (H v) = H v) :
    ∃ τ : L ≃ₐ[K] L, (∀ t, τ (entries ar t) = entries ar t) ∧
      (∀ v, conjugatePlane τ (H v) = H v) ∧
      (∀ I : Packet ι n L, preserved ar I → I ≤ H → euler (rk I) (rk H - rk I) = 0 →
        ∀ v, conjugatePlane τ (I v) = conjugatePlane σ (I v)) ∧
      (∀ J : Packet ι n L, preserved ar J → H ≤ J → euler (rk J - rk H) (dims ι n - rk J) = 0 →
        ∀ v, conjugatePlane τ (J v) = J v) := by
  obtain ⟨g, X, _, hX, _⟩ := PacketChart.common K (H := H) (P := H) rfl rfl
  have hp : preserved ar (g.packet X) := hX.symm ▸ h.keep
  have hs : ∀ v, conjugatePlane σ (g.packet X v) = g.packet X v := by rw [hX]; exact hσ
  have hx := (g.generic_parameters hi (rk_nonneg H) h.zero hp).1
  rw [← hX]
  exact g.supported sep hx hp σ ha hs

end ThreePlane.Exchange
