module

public import ThreeGlobal.ExchangePermConverse

/-!
# Detecting the two coordinates of a rectangular grid

An injective map preserving the relation of sharing a row or column
in both directions factors coordinatewise as soon as one pair of
distinct cells retains its coordinate type.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv

variable {A B C D : Type} {f : A × B → C × D}

def shares (u v : A × B) : Prop := u.1 = v.1 ∨ u.2 = v.2

structure Grid (f : A × B → C × D) : Prop where
  inj : Function.Injective f
  line : ∀ u v, shares u v ↔ shares (f u) (f v)

def Aligned (f : A × B → C × D) : Prop :=
  ∃ x y, x ≠ y ∧ ((x.1 = y.1 ∧ (f x).1 = (f y).1) ∨
    (x.2 = y.2 ∧ (f x).2 = (f y).2))

def Factors (f : A × B → C × D) : Prop :=
  ∃ (σ : A → C) (τ : B → D), Function.Injective σ ∧ Function.Injective τ ∧
    ∀ a b, f (a,b) = (σ a,τ b)

private theorem row {x y : A × B} (ne : x ≠ y) (eq : x.1 = y.1) (z : A × B) :
    z.1 = x.1 ↔ shares z x ∧ shares z y := by
  refine ⟨fun h => ⟨.inl h,.inl (h.trans eq)⟩,?_⟩
  rintro ⟨a|a,b|b⟩
  · exact a
  · exact a
  · exact b.trans eq.symm
  exact (ne (Prod.ext eq (a.symm.trans b))).elim

theorem Grid.from_row (h : Grid f) {x y : A × B}
    (ne : x ≠ y) (eq : x.1 = y.1) (same : (f x).1 = (f y).1) : Factors f := by
  have full (z : A × B) : (f z).1 = (f x).1 ↔ z.1 = x.1 := by
    rw [row (h.inj.ne ne) same,row ne eq,h.line,h.line]
  let τ (b : B) := (f (x.1,b)).2
  have fixed (b : B) : (f (x.1,b)).1 = (f x).1 := (full _).mpr rfl
  have inj : Function.Injective τ := by
    intro b d e
    exact (Prod.mk.inj (h.inj (Prod.ext ((fixed b).trans (fixed d).symm) e))).2
  have col (a : A) (b : B) : (f (a,b)).2 = τ b := by
    by_cases r : a = x.1
    · rw [r]
    have s := (h.line (a,b) (x.1,b)).mp (.inr rfl)
    exact s.resolve_left (fun l => r ((full _).mp (l.trans (fixed b))))
  let σ (a : A) := (f (a,x.2)).1
  have first (a : A) (b : B) : (f (a,b)).1 = σ a := by
    by_cases c : b = x.2
    · rw [c]
    have s := (h.line (a,b) (a,x.2)).mp (.inl rfl)
    exact s.resolve_right (fun r =>
      c (inj ((col a b).symm.trans (r.trans (col a x.2)))))
  refine ⟨σ,τ,?_,inj,fun a b => Prod.ext (first a b) (col a b)⟩
  intro a c e
  exact (Prod.mk.inj (h.inj (Prod.ext e ((col a x.2).trans (col c x.2).symm)))).1

theorem Grid.transpose (h : Grid f) : Grid (fun z : B × A => (f z.swap).swap) := by
  refine ⟨(prodComm C D).injective.comp (h.inj.comp (prodComm B A).injective),?_⟩
  intro u v
  have t := h.line u.swap v.swap
  exact or_comm.trans (t.trans or_comm)

theorem Grid.factor (h : Grid f) (align : Aligned f) : Factors f := by
  obtain ⟨x,y,ne,⟨a,b⟩|⟨a,b⟩⟩ := align
  · exact h.from_row ne a b
  obtain ⟨τ,σ,i,k,d⟩ := h.transpose.from_row ((prodComm A B).injective.ne ne) a b
  exact ⟨σ,τ,k,i,fun x y => congrArg Prod.swap (d y x)⟩

/-- A longer row cannot map injectively to distinct rows. -/
theorem aligned_of_size [Fintype B] [Fintype C] [Nonempty A]
    (f : A × B → C × D) (large : Fintype.card C < Fintype.card B) : Aligned f := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have bad : ¬ Function.Injective (fun b => (f (a,b)).1) :=
    fun i => large.not_ge (Fintype.card_le_of_injective _ i)
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨b,d,h,n⟩ := bad
  exact ⟨(a,b),(a,d),fun eq => n (Prod.mk.inj eq).2,.inl ⟨rfl,h⟩⟩

end ThreePlane.Exchange.Letters.Johnson
