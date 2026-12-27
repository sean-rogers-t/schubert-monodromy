module

public import ThreeGlobal.ExchangeJohnsonTransport
public import ThreeGlobal.ExchangeWreathFibers

/-!
# Recovering the letter action on subsets from exchange numbers

An exchange isometry is induced by a letter permutation provided that
in the balanced case with at least two letters per side one triple
retains its coordinate type. There is no triple test in other cases.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ} {F : Perm (Subsets Λ j)}
  {s : Subsets Λ j} {f : Cell s → Cell (F s)}

/-- Combine the maps on the two complementary sets of letters. -/
theorem glue [Finite Λ] {t : Subsets Λ j} {f : Cell s → Cell t} (h : Factors f) :
    ∃ P : Perm Λ, (∀ a ∈ s.val, P a ∈ t.val) ∧
      ∀ p, (f p).1.val = P p.1.val ∧ (f p).2.val = P p.2.val := by
  obtain ⟨σ,τ,i,k,eq⟩ := h
  let g (x : Λ) := if hx : x ∈ s.val then (σ ⟨x,hx⟩).val else (τ ⟨x,hx⟩).val
  have inj : Function.Injective g := by
    intro x y e
    unfold g at e
    split_ifs at e with hx hy hy
    · exact congrArg Subtype.val (i (Subtype.ext e))
    · exact ((τ ⟨y,hy⟩).prop (e ▸ (σ ⟨x,hx⟩).prop)).elim
    · exact ((τ ⟨x,hx⟩).prop (e.symm ▸ (σ ⟨y,hy⟩).prop)).elim
    exact congrArg Subtype.val (k (Subtype.ext e))
  refine ⟨ofBijective g (Finite.injective_iff_bijective.mp inj),?_,?_⟩
  · intro a ha
    rw [ofBijective_apply,show g a = _ from dite_eq_left ha]
    exact (σ ⟨a,ha⟩).prop
  rintro ⟨a,b⟩
  simp only [eq,ofBijective_apply,g,dite_eq_left a.prop,dite_eq_right b.prop,and_self]

/-- If two subsets correspond at the anchor and all improving rectangles
correspond, the same letter permutation carries every subset. -/
theorem recover {P : Perm Λ} (base : ∀ a ∈ s.val, P a ∈ (F s).val)
    (rect : ∀ t, ∀ a ∈ s.val, ∀ b ∉ s.val,
      a ∉ t.val ∧ b ∈ t.val ↔ P a ∉ (F t).val ∧ P b ∈ (F t).val) :
    F = subsetAction Λ j P := by
  have send (t : Subsets Λ j) (x : Λ) (xt : x ∈ t.val) : P x ∈ (F t).val := by
    by_cases st : s = t
    · subst t
      exact base x xt
    obtain ⟨u,us,ut⟩ := not_subset.mp (show ¬s.val ⊆ t.val from fun e =>
      st (Subtype.ext (eq_of_subset_of_card_le e (t.prop.trans s.prop.symm).le)))
    by_cases xs : x ∈ s.val
    · obtain ⟨v,vt,vs⟩ := not_subset.mp (show ¬t.val ⊆ s.val from fun e =>
        Ne.symm st (Subtype.ext (eq_of_subset_of_card_le e (s.prop.trans t.prop.symm).le)))
      have pv := ((rect t u us v vs).mp ⟨ut,vt⟩).2
      exact by_contra fun a => ((rect t x xs v vs).mpr ⟨a,pv⟩).1 xt
    exact ((rect t u us x xs).mp ⟨ut,xt⟩).2
  apply Perm.ext
  intro t
  apply Subtype.ext
  symm
  refine eq_of_subset_of_card_le ?_ ((F t).prop.trans (subsetAction Λ j P t).prop.symm).le
  intro y hy
  obtain ⟨x,rfl⟩ := P.surjective y
  exact send t x (((tracks_subsetAction Λ j) P t x).mp hy)

theorem Transport.lift [Finite Λ] (h : Transport F s f)
    (pres : Preserves F) (orient : Aligned f) :
    ∃ P, F = subsetAction Λ j P := by
  obtain ⟨P,base,moves⟩ := glue (h.factor orient)
  refine ⟨P,recover base ?_⟩
  intro t a ha b hb
  let p : Cell s := (⟨a,ha⟩,⟨b,hb⟩)
  have rect := improves (F s) (F t) (f p)
  rw [← h.move,pres,pres,(moves p).1,(moves p).2] at rect
  exact (improves s t p).symm.trans rect

omit [DecidableEq Λ] in
theorem singleton_lift (F : Perm (Subsets Λ 1)) : ∃ P, F = subsetAction Λ 1 P := by
  let e := Wreath.singletons Λ
  let P := e.symm.permCongr F
  refine ⟨P,Perm.ext ?_⟩
  intro s
  obtain ⟨x,rfl⟩ := e.surjective s
  have eq : e (P x) = F (e x) := by
    rw [show P x = _ from permCongr_apply e.symm F x,e.apply_symm_apply,symm_symm]
  rw [← eq]
  exact Subtype.ext (Finset.map_singleton P.toEmbedding x).symm

/-- The local reconstruction criterion. One oriented triple is required
only at a balanced, nonsingleton-subset level. -/
theorem lift [Fintype Λ] (F : Perm (Subsets Λ j)) (lo : 1 ≤ j)
    (hi : 2*j ≤ Fintype.card Λ)
    (distances : ∀ x y, ((F x).val \ (F y).val).card = (x.val \ y.val).card)
    (orient : 2 ≤ j → 2*j = Fintype.card Λ → Oriented F) :
    ∃ P, F = subsetAction Λ j P := by
  have pres : Preserves F := distances
  rcases lo.eq_or_lt with e|e
  · subst j
    exact singleton_lift F
  rcases hi.eq_or_lt with b|b
  · obtain ⟨_,_,t,h⟩ := (orient e b).transport pres
    exact t.lift pres h
  obtain ⟨_,_,t,h⟩ := pres.unbalanced lo b
  exact t.lift pres h

end ThreePlane.Exchange.Letters.Johnson
