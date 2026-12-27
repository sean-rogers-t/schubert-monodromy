module

public import ThreeGlobal.ExchangeImages
public import Mathlib.Order.Setoid.Basic

/-!
# Permutation actions with a fixed fiber coordinate system

The acting groups are allowed to have kernels. All statements compare
their permutation images. The coordinate map identifies the fibers of its
first component with copies of the same set.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I}

/-- A partition of the indices preserved by the base action. -/
def Invariant (q : Q →* Perm I) (B : Setoid I) : Prop :=
  ∀ δ i j, B.r (q δ i) (q δ j) ↔ B.r i j

/-- The letter permutation must be identical throughout each class. -/
def Constant (B : Setoid I) (σ : I → Perm Λ) : Prop :=
  ∀ i j, B.r i j → σ i = σ j

/-- The given element carries fiber i to fiber j by the given permutation
of the letters. This is an equality on every point of the fiber. -/
def At (π : G →* Perm Ω) (α : Perm Λ →* Perm Y) (e : Ω ≃ I × Y)
    (g : G) (i j : I) (p : Perm Λ) : Prop :=
  ∀ y : Y, e (π g (e.symm (i,y))) = (j,α p y)

/-- The coordinate permutation uses σ at the source index. -/
def Sends (π : G →* Perm Ω) (q : Q →* Perm I) (α : Perm Λ →* Perm Y)
    (e : Ω ≃ I × Y) (g : G) (δ : Q) (σ : I → Perm Λ) : Prop :=
  ∀ i, At π α e g i (q δ i) (σ i)

/-- Every element has the required form and the projected action is all
of q. A lift can still have nontrivial letter transport. -/
structure Transport (π : G →* Perm Ω) (q : Q →* Perm I) (α : Perm Λ →* Perm Y)
    (e : Ω ≃ I × Y) (B : Setoid I) : Prop where
  forward : ∀ g, ∃ δ σ, Constant B σ ∧ Sends π q α e g δ σ
  covers : ∀ δ, ∃ g σ, Constant B σ ∧ Sends π q α e g δ σ

/-- Equality of permutation images in coordinates, including the converse
that every permitted choice occurs. For B = ⊥ this is the full imprimitive
wreath product. -/
structure Exact (π : G →* Perm Ω) (q : Q →* Perm I) (α : Perm Λ →* Perm Y)
    (e : Ω ≃ I × Y) (B : Setoid I) : Prop where
  forward : ∀ g, ∃ δ σ, Constant B σ ∧ Sends π q α e g δ σ
  backward : ∀ δ σ, Constant B σ → ∃ g, Sends π q α e g δ σ

/-- A uniform letter permutation on the class of i and the identity on
every other fiber. -/
def OnClass (π : G →* Perm Ω) (α : Perm Λ →* Perm Y) (e : Ω ≃ I × Y)
    (B : Setoid I) (g : G) (i : I) (p : Perm Λ) : Prop :=
  (∀ j, B.r i j → At π α e g j j p) ∧ (∀ j, ¬ B.r i j → At π α e g j j 1)

theorem invariant_bot (q : Q →* Perm I) : Invariant q ⊥ :=
  fun δ _ _ => (q δ).injective.eq_iff

theorem constant_bot (σ : I → Perm Λ) : Constant ⊥ σ := fun _ _ h => congrArg σ h

theorem Exact.transport (h : Exact π q α e B) : Transport π q α e B := by
  refine ⟨h.forward,fun δ => ?_⟩
  have hc : Constant B (fun _ => (1 : Perm Λ)) := fun _ _ _ => rfl
  obtain ⟨g,hg⟩ := h.backward δ _ hc
  exact ⟨g,_,hc,hg⟩

variable {g h : G} {i j k : I} {p t : Perm Λ}

theorem At.one : At π α e 1 i i 1 := by
  intro y
  rw [map_one,map_one,Perm.one_apply,Perm.one_apply,e.apply_symm_apply]

theorem At.mul (hg : At π α e g j k p) (hh : At π α e h i j t) :
    At π α e (g*h) i k (p*t) := by
  intro y
  have hy := e.symm_apply_eq.mpr (hh y).symm
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,← hy,hg]

theorem At.inv (hg : At π α e g i j p) : At π α e g⁻¹ j i p⁻¹ := by
  intro y
  apply e.symm.injective
  apply (π g).injective
  rw [e.symm_apply_apply,map_inv,Perm.inv_def,Equiv.apply_symm_apply]
  apply e.injective
  rw [e.apply_symm_apply,hg,map_inv,Perm.inv_def,Equiv.apply_symm_apply]

theorem At.same [Nonempty Y] (hg : At π α e g i j p) (hh : At π α e g i k t) :
    j = k ∧ α p = α t := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact ⟨congrArg Prod.fst ((hg y).symm.trans (hh y)),
    Perm.ext fun z => congrArg Prod.snd ((hg z).symm.trans (hh z))⟩

theorem OnClass.one : OnClass π α e B 1 i 1 := ⟨fun _ _ => At.one,fun _ _ => At.one⟩

theorem OnClass.mul (hg : OnClass π α e B g i p) (hh : OnClass π α e B h i t) :
    OnClass π α e B (g*h) i (p*t) := by
  refine ⟨fun j hj => (hg.1 j hj).mul (hh.1 j hj),fun j hj => ?_⟩
  simpa only [one_mul] using (hg.2 j hj).mul (hh.2 j hj)

theorem OnClass.congr (hg : OnClass π α e B g i p) (eq : α p = α t) :
    OnClass π α e B g i t :=
  ⟨fun j hj y => by rw [hg.1 j hj,eq],hg.2⟩

/-- Conjugating a class-supported element transports its whole class. -/
theorem OnClass.conjugate {δ : Q} {σ : I → Perm Λ} (hg : OnClass π α e B g i p)
    (inv : Invariant q B) (hc : Constant B σ) (hh : Sends π q α e h δ σ) :
    OnClass π α e B (h*g*h⁻¹) (q δ i) (σ i * p * (σ i)⁻¹) := by
  constructor <;> intro j hj <;> obtain ⟨k,rfl⟩ := (q δ).surjective j
  · have hk := (inv δ i k).mp hj
    rw [hc i k hk]
    exact ((hh k).mul (hg.1 k hk)).mul (hh k).inv
  have hk := mt (inv δ i k).mpr hj
  simpa only [mul_one,mul_inv_cancel] using ((hh k).mul (hg.2 k hk)).mul (hh k).inv

/-- Equality of the action on a class with a letter action at a single
index is enough, since the transport is constant on each class. -/
theorem OnClass.conjugate_inside [Nonempty Y] (hg : OnClass π α e B g i p)
    (inv : Invariant q B) (tr : Transport π q α e B) (hh : At π α e h i i t) :
    OnClass π α e B (h*g*h⁻¹) i (t * p * t⁻¹) := by
  obtain ⟨δ,σ,hc,hs⟩ := tr.forward h
  obtain ⟨e1,e2⟩ := (hs i).same hh
  have a := hg.conjugate inv hc hs
  rw [e1] at a
  exact a.congr (by rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,e2])

end ThreePlane.Exchange.Wreath
