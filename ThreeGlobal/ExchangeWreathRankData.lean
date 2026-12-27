module

public import ThreeGlobal.ExchangeWreathInternal

/-!
# Inputs for the complete-component induction step

The rank and distance hypotheses are stated in the original point set,
so they do not depend on the letter coordinates subsequently chosen.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Ω I Y D K C : Type} [Group G] [LinearOrder D] [LinearOrder K]
  {π : G →* Perm Ω} {q : G →* Perm I} {e : Ω ≃ I × Y}
  {d : Ω → Ω → D} {r : I → I → K} {f : Ω → I} {color : Ω → C}
  {g : G} {S : Set G} {b : D}

/-- The rank-color input. The distinguished swap and its conjugates
have nearest displacement. The remaining conditions apply to the
generators used on the quotient. -/
structure RankData (π : G →* Perm Ω) (f : Ω → I) (d : Ω → Ω → D) (b : D)
    (color : Ω → C) (g : G) (S : Set G) : Prop where
  stable : ∀ h x y, color x = color y → color (π h x) = color (π h y)
  separate : ∀ x y, f x = f y → color x = color y → x = y
  nearest : ∀ h, EqualOnShorter (π (h*g*h⁻¹)) d color
  specialize : ∀ h ∈ S, ShorterRule (π h) d color
  dependencies : ∀ h ∈ S, ∃ depends, RankRules (π h) d b color depends

/-- Simultaneous comparisons on the two actions. A sign is represented
by a proposition. The final implication is only needed on moved indices. -/
structure GeneratorData (π : G →* Perm Ω) (q : G →* Perm I) (f : Ω → I)
    (d : Ω → Ω → D) (r : I → I → K) (S : Set G) : Prop where
  generate : Generates q S
  involutive : ∀ h ∈ S, Function.Involutive (π h)
  comparisons : ∀ h ∈ S, ∃ (side : I → Prop) (sign : Ω → Prop),
    Comparison (q h) r side ∧ Comparison (π h) d sign ∧
      ∀ x y, q h (f x) ≠ f x → q h (f y) ≠ f y → side (f x) ≠ side (f y) → sign x ≠ sign y

theorem quotient_involutive (onto : Function.Surjective f)
    (proj : ∀ x, f (π g x) = q g (f x)) (inv : Function.Involutive (π g)) :
    Function.Involutive (q g) := by
  intro i
  obtain ⟨x,rfl⟩ := onto i
  rw [← proj,← proj,inv]

theorem Exact.rechart (stage : Exact π q (natural Y) e ⊥) (t : I → Perm Y) :
    Exact π q (natural Y) (rechart e t) ⊥ := by
  constructor
  · intro h
    obtain ⟨δ,σ,_,s⟩ := stage.forward h
    exact ⟨δ,change t (q δ) σ,constant_bot _,fun i => (s i).rechart t⟩
  intro δ σ _
  let τ (i : I) := (t (q δ i))⁻¹ * σ i * t i
  obtain ⟨h,s⟩ := stage.backward δ τ (constant_bot _)
  exact ⟨h,fun i => by simpa only [τ,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
    using (s i).rechart t⟩

theorem exact_of_rechart {t : I → Perm Y} (stage : Exact π q (natural Y) (rechart e t) ⊥) :
    Exact π q (natural Y) e ⊥ := by
  have eq : rechart (rechart e t) (fun i => (t i)⁻¹) = e := by
    apply Equiv.ext
    intro x
    exact Prod.ext rfl ((t (e x).1).symm_apply_apply (e x).2)
  exact eq ▸ stage.rechart (fun i => (t i)⁻¹)

theorem RankData.colors [Fintype Y] [DecidableEq Y] {B : Setoid I}
    (rank : RankData π (fun x => (e x).1) d b color g S)
    (m : MatchedSwaps π e B d (Set.range fun h : G => h*g*h⁻¹))
    (stage : Exact π q (natural Y) e B) : Colors π e B color := by
  apply m.colors stage rank.stable
  · intro i a v eq
    have same := rank.separate (e.symm (i,a)) (e.symm (i,v))
      (by rw [e.apply_symm_apply,e.apply_symm_apply]) eq
    exact (Prod.mk.inj (e.symm.injective same)).2
  rintro _ ⟨h,rfl⟩
  exact rank.nearest h

end ThreePlane.Exchange.Wreath
