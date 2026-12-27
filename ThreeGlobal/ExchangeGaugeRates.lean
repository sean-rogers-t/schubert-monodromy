module

public import ThreeGlobal.ExchangeGaugeReverse
public import ThreeGlobal.ExchangeExterior

/-!
# Derivations on the complementary pair slots

One dependence on the common restriction and the exterior forces
every remaining slot of a divisorial tuple to be free over that
pair. Thus every rate vanishing on the two indicated blocks lifts
to a derivation of the ambient field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction

variable {K L I J T ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r t : VectorZ ι n} {d f : ArmVertex ι n → ℕ}

theorem Branch.divisor_rates [CharZero K] [Finite I] [Finite J] {x : I → L}
    (ht : (entryIdeal K x).height ≤ 1) (u : J → I) (inj : Function.Injective u)
    (dep : ¬ AlgebraicIndependent K (x ∘ u)) (z : I → L) (zero : ∀ j, z (u j) = 0) :
    ∃ δ : Derivation K L L, ∀ i, δ (x i) = z i := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  let S := (Set.range u)ᶜ
  let := Fintype.ofFinite ↥S
  have free := (divisor_projection ht u inj rfl dep).2
  obtain ⟨δ,h⟩ := Four.Data.independent_iff.mp free (fun i => z i.val)
  refine ⟨δ.restrictScalars K,fun i => ?_⟩
  by_cases a : i ∈ Set.range u
  · obtain ⟨j,rfl⟩ := a
    rw [zero j]
    exact δ.map_algebraMap (fieldEntries K (x ∘ u) j)
  exact h ⟨i,a⟩

namespace Block.Chart

variable (a : Chart K d r) (c : Chart K f t) (x : a.Slot → L) (y : c.Slot → L)
    (B : ArrowMaps f d L) (F : VertexMaps (c.size true) (a.size false) L)

/-- The complementary variables can be varied simultaneously, at fixed A and D. -/
def Flexible : Prop :=
  ∀ z : a.PairSlot c → L,
    (∀ i, z (.inl (.inl (a.pick true i))) = 0) →
    (∀ i, z (.inl (.inr (c.pick false i))) = 0) →
    ∃ δ : Derivation K L L, ∀ i, δ (a.pairParameters c x y B F i) = z i

theorem flexible_of_bound [CharZero K] [Fintype ι] [Finite T] (w : T → L)
    (ht : (entryIdeal K (Sum.elim (a.pairParameters c x y B F) w)).height ≤ 1)
    (dep : ¬ AlgebraicIndependent K (Sum.elim (values (a.family x true))
      (values (c.family y false)))) :
    a.Flexible c x y B F := by
  let u : Index (a.size true) ⊕ Index (c.size false) → a.PairSlot c ⊕ T :=
    Sum.elim (fun i => .inl (.inl (.inl (a.pick true i))))
      (fun j => .inl (.inl (.inr (c.pick false j))))
  have inj : Function.Injective u := by
    rintro (i|i) (j|j) e
    all_goals simp only [u,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at e
    · exact congrArg _ (a.pick_injective _ e)
    · cases e
    · cases e
    exact congrArg _ (c.pick_injective _ e)
  have h : Sum.elim (a.pairParameters c x y B F) w ∘ u =
      Sum.elim (values (a.family x true)) (values (c.family y false)) := by
    funext i
    rcases i with (⟨b,j,k⟩|⟨b,j,k⟩) <;> rfl
  intro z p q
  obtain ⟨δ,e⟩ := divisor_rates ht u inj (h.symm ▸ dep)
    (Sum.elim z 0) (fun i => by cases i with | inl j => exact p j | inr k => exact q k)
  exact ⟨δ,fun i => e (.inl i)⟩

end Block.Chart

end ThreePlane.Exchange
