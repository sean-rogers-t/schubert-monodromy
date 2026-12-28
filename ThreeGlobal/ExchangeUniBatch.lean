module

public import ThreeGlobal.ExchangeUniProbe

/-! All answers in a batch are realized at one and the same root.
Factoring the modulus and choosing an explicit algebraic closure are
both unnecessary at runtime. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

variable {σ α E : Type} [DecidableEq α] [Field E] [Algebra (Base T) E]

def batch (y : σ → Uni T) (p : α → QF T σ) :
    List α → Uni T → Uni T × (α → Bool)
  | [], h => (h, fun _ => false)
  | i :: l, h =>
    let r := probe y (p i) h
    let s := batch y p l r.1
    (s.1,fun j => if j = i then r.2 else s.2 j)

theorem batch_ok (E : Type) [Field E] [Algebra (Base T) E]
    (y : σ → Uni T) (p : α → QF T σ) (l : List α) (h : Uni T)
    (hh : nonconstant h = true) :
    nonconstant (batch y p l h).1 = true ∧
    ∀ z : E, aeval z (readU (batch y p l h).1) = 0 →
      aeval z (readU h) = 0 ∧ ∀ i ∈ l,
        ((batch y p l h).2 i = true ↔
          QF.Holds (algebraMap (Base T) E ∘ params) (point y z) (p i)) := by
  induction l generalizing h with
  | nil => exact ⟨hh,fun _ hz => ⟨hz,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨d,r⟩ := probe_ok (E := E) y (p i) h hh
    obtain ⟨e,s⟩ := ih _ d
    refine ⟨e,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := s z hz
    refine ⟨(r z a).1,fun j hj => ?_⟩
    simp only [batch]
    split
    next hji => subst j; exact (r z a).2
    next hji => exact b j ((List.mem_cons.mp hj).resolve_left hji)

variable [Fintype α] [Encodable α]

def answers (y : σ → Uni T) (p : α → QF T σ) (h : Uni T) : α → Bool :=
  (batch y p (Encodable.sortedUniv α) h).2

theorem answers_realized (E : Type) [Field E] [IsAlgClosed E] [Algebra (Base T) E]
    (y : σ → Uni T) (p : α → QF T σ) (h : Uni T) (hh : nonconstant h = true) :
    ∃ z : E, aeval z (readU h) = 0 ∧ ∀ i,
      (answers y p h i = true ↔
        QF.Holds (algebraMap (Base T) E ∘ params) (point y z) (p i)) := by
  obtain ⟨d,r⟩ := batch_ok E y p (Encodable.sortedUniv α) h hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero E _
    (natDegree_pos_iff_degree_pos.mp ((nonconstant_iff _).mp d)).ne'
  exact ⟨z,(r z hz).1,fun i => (r z hz).2 i (Encodable.mem_sortedUniv i)⟩

end ThreePlane.Compute.Code
