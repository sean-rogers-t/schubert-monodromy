module

public import ThreeGlobal.ExchangeQueryBase

/-!
# Optimal simultaneous selection of tests

A set of tests recognizes a single code fiber precisely when it reads
every bit. It then distinguishes all fibers at once. A subcollection
of permitted tests attaining the sharp cardinal bound always exists.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

variable {D B T A : Type} {code : D → B → Bool} {value : T → D → A}
    {d₀ : D} {good : T → Prop} {t : T} {b c : B}

theorem OneBit.complete_iff (onto : Function.Surjective code) (single : OneBit code value)
    (d₀ : D) (good : T → Prop) :
    (∀ d, (∀ t, good t → value t d = value t d₀) → code d = code d₀) ↔
      ∀ b, ∃ t, good t ∧ ReadsBit code value t b := by
  refine ⟨fun sep => single.witness onto sep,?_⟩
  intro seen d same
  funext b
  obtain ⟨t,g,h⟩ := seen b
  exact (h _ _).mp (same t g)

theorem OneBit.separates (onto : Function.Surjective code) (single : OneBit code value)
    (complete : ∀ d, (∀ t, good t → value t d = value t d₀) → code d = code d₀)
    (d e : D) : (∀ t, good t → value t d = value t e) ↔ code d = code e := by
  refine ⟨fun same => ?_,fun h t _ => single.invariant h t⟩
  funext b
  obtain ⟨t,g,h⟩ := single.witness onto complete b
  exact (h _ _).mp (same t g)

theorem optimal_tests [Finite B] (onto : Function.Surjective code) (single : OneBit code value)
    (complete : ∀ d, (∀ t, good t → value t d = value t d₀) → code d = code d₀) :
    ∃ S : Finset T, S.card = Nat.card B ∧ (∀ t ∈ S, good t) ∧
      ∀ d e, (∀ t ∈ S, value t d = value t e) ↔ code d = code e := by
  classical
  let := Fintype.ofFinite B
  choose f g h using single.witness onto complete
  have inj : Function.Injective f := by
    intro b c eq
    exact (h b).unique onto (eq.symm ▸ h c)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Nat.card_eq_fintype_card]
  · intro t ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    exact g b
  intro d e
  refine ⟨fun same => ?_,fun eq t _ => single.invariant eq t⟩
  funext b
  exact (h b _ _).mp (same (f b) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem test_lower_bound (onto : Function.Surjective code) (single : OneBit code value)
    (U : Finset T)
    (detect : ∀ d, (∀ t ∈ U, value t d = value t d₀) → code d = code d₀) :
    Nat.card B ≤ U.card := by
  choose f mem h using single.witness onto (good := fun t => t ∈ U) detect
  let g : B → U := fun b => ⟨f b,mem b⟩
  have inj : Function.Injective g := by
    intro b c eq
    have same : f b = f c := congrArg Subtype.val eq
    exact (h b).unique onto (same.symm ▸ h c)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_le_card_of_injective g inj

end ThreePlane.Exchange.Wreath
