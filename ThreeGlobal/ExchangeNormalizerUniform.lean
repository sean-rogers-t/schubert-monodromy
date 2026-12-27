module

public import ThreeGlobal.ExchangeNormalizerLayer

/-!
# Counting the choices with one common orientation per layer
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable [Fintype Λ] {c : Isometries (@Johnson.dist Λ _ j) → C → Bool}

abbrev UniformChoices (I : Type) (c : Isometries (@Johnson.dist Λ _ j) → C → Bool) :=
  {F : I → Isometries (@Johnson.dist Λ _ j) // ∀ i l, c (F i) = c (F l)}

theorem Coordinates.uniform_count (I : Type) [Nonempty I] [Finite I] [Finite C]
    (k : Coordinates (subsetAction Λ j) Johnson.dist c)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    Nat.card (UniformChoices I c) =
      2 ^ Nat.card C * (Fintype.card Λ).factorial ^ Nat.card I := by
  choose f hf using k.onto
  let localMap (b : C → Bool) (p : Perm Λ) : Isometries (@Johnson.dist Λ _ j) :=
    ⟨subsetAction Λ j p * (f b).val,fun x y =>
      (Johnson.action_dist p _ _).trans ((f b).prop x y)⟩
  have code (b p) : c (localMap b p) = b :=
    ((k.fibers (f b) (localMap b p)).mpr ⟨p,fun _ => rfl⟩).symm.trans (hf b)
  let lift (a : (C → Bool) × (I → Perm Λ)) : UniformChoices I c :=
    ⟨fun i => localMap a.1 (a.2 i),fun i l => (code _ _).trans (code _ _).symm⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have inj : Function.Injective lift := by
    rintro ⟨b,p⟩ ⟨d,t⟩ h
    have same (l) : localMap b (p l) = localMap d (t l) :=
      congrFun (congrArg Subtype.val h) l
    have eq : b = d := by rw [← code b (p i),same,code]
    subst d
    refine Prod.ext rfl (funext fun l => subsetAction_injective lo (by omega) ?_)
    exact mul_right_cancel (congrArg Subtype.val (same l))
  have sur : Function.Surjective lift := by
    intro F
    let b := c (F.val i)
    choose p hp using fun l => (k.fibers (f b) (F.val l)).mp ((hf b).trans (F.prop i l))
    exact ⟨(b,p),Subtype.ext (funext fun l => Subtype.ext (Perm.ext (hp l)))⟩
  rw [← Nat.card_congr (Equiv.ofBijective lift ⟨inj,sur⟩),Nat.card_prod,Nat.card_fun,
    Nat.card_fun,Nat.card_perm,Nat.card_eq_fintype_card (α := Λ),
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]

theorem Numbering.normalizer_step [Fintype I] [Nonempty (Subsets Λ j)]
    (a : Numbering q xs w) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (s : Exact π q (subsetAction Λ j) e ⊥)
    (k : Coordinates (subsetAction Λ j) Johnson.dist c) :
    Nat.card (pairNormalizer π) =
      Nat.card (UniformChoices I c) * Nat.card (pairNormalizer q) := by
  let d := Equiv.ofBijective _ ⟨Isometries.assemble_injective (w := w) e,
    Isometries.assemble_surjective a e⟩
  let b : UniformChoices I c × NormalIsometries q w ≃
      NormalIsometries π (stepNumber e w) :=
    Equiv.subtypeProdEquivProd.symm.trans
      (d.subtypeEquiv fun t => (a.normalizes_assemble lo hi s k t.1 t.2).symm)
  rw [(Numbering.layer a lo hi s).normalizer_card,← Nat.card_congr b,
    Nat.card_prod,a.normalizer_card]

end ThreePlane.Exchange.Wreath
