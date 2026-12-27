module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of one orientation bit

Every answer is constant or depends on just one bit. Surjectivity of
the code lets us flip that bit alone. A test that observes the change
then reads the bit exactly, whatever the codomain of the answer.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

variable {D B T A : Type} {code : D → B → Bool} {value : T → D → A}
    {d₀ : D} {good : T → Prop} {t : T} {b c : B}

abbrev OneBit (code : D → B → Bool) (value : T → D → A) : Prop :=
  ∀ t, (∀ d e, value t d = value t e) ∨
    ∃ b, ∀ d e, code d b = code e b → value t d = value t e

def ReadsBit (code : D → B → Bool) (value : T → D → A) (t : T) (b : B) : Prop :=
  ∀ d e, value t d = value t e ↔ code d b = code e b

theorem OneBit.invariant (h : OneBit code value) {d e : D} (eq : code d = code e)
    (t : T) : value t d = value t e := by
  obtain f|⟨b,f⟩ := h t
  · exact f d e
  exact f d e (congrFun eq b)

theorem one_flip (onto : Function.Surjective code) (d₀ : D) (b : B) :
    ∃ d, code d b ≠ code d₀ b ∧ ∀ c, c ≠ b → code d c = code d₀ c := by
  classical
  obtain ⟨d,hd⟩ := onto (Function.update (code d₀) b (!code d₀ b))
  refine ⟨d,?_,fun c ne => ?_⟩
  · rw [hd,Function.update_self]
    cases code d₀ b <;> decide
  rw [hd,Function.update_of_ne ne]

theorem ReadsBit.unique (onto : Function.Surjective code)
    (x : ReadsBit code value t b) (y : ReadsBit code value t c) : b = c := by
  obtain ⟨d₀,_⟩ := onto (fun _ => false)
  obtain ⟨d,diff,same⟩ := one_flip onto d₀ b
  exact by_contra fun ne => diff ((x d d₀).mp ((y d d₀).mpr (same c (Ne.symm ne))))

theorem OneBit.reads (single : OneBit code value) {d : D}
    (same : ∀ c, c ≠ b → code d c = code d₀ c) (ne : value t d ≠ value t d₀) :
    ReadsBit code value t b := by
  obtain f|⟨c,f⟩ := single t
  · exact (ne (f d d₀)).elim
  have eq : c = b := by_contra fun k => ne (f d d₀ (same c k))
  subst c
  have diff : code d b ≠ code d₀ b := fun u => ne (f d d₀ u)
  intro x y
  refine ⟨fun h => ?_,f x y⟩
  by_contra mismatch
  have two {u v w : Bool} (a : u ≠ v) (b : w ≠ v) : u = w :=
    (Bool.eq_not_of_ne a).trans (Bool.eq_not_of_ne b).symm
  apply ne
  by_cases p : code d b = code x b
  · exact (f d x p).trans (h.trans (f y d₀ (two (Ne.symm mismatch) (p ▸ diff.symm))))
  exact (f d y (two p (Ne.symm mismatch))).trans
    (h.symm.trans (f x d₀ (two (Ne.symm p) diff.symm)))

theorem OneBit.witness (onto : Function.Surjective code) (single : OneBit code value)
    (complete : ∀ d, (∀ t, good t → value t d = value t d₀) → code d = code d₀) (b : B) :
    ∃ t, good t ∧ ReadsBit code value t b := by
  obtain ⟨d,diff,same⟩ := one_flip onto d₀ b
  have ne : ¬ ∀ t, good t → value t d = value t d₀ :=
    fun h => diff (congrFun (complete d h) b)
  obtain ⟨t,h⟩ := not_forall.mp ne
  obtain ⟨g,u⟩ := not_imp.mp h
  exact ⟨t,g,single.reads same u⟩

end ThreePlane.Exchange.Wreath
