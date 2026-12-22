module

public import Schubert.MixedTail

@[expose] public section

/-! # Rigidity after deletion of one mixed equation

All equations except the selected p-coordinate at mark i already
force the graph part to be a scalar multiple of A. In particular the
other colors at mark i must still be imposed.
-/

namespace Schubert.Fold.Pattern
open Module Matrix Cyclic Finset
variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq ι] {a : ι → ℕ} (P : Pattern K α β a)

theorem ordinary_zero {s : ι} {b : β} (mem : s ∈ row P.color b)
    (left : s = P.i → b ≠ P.p) (right : s = P.j → b ≠ P.q) :
    (P.A *ᵥ P.v s) b = 0 ∧ P.ratio s b = 0 := by
  have zero : (P.A *ᵥ P.v s) b = 0 := by
    by_cases bp : b = P.p
    · subst b
      exact (P.first _).mpr (mem_erase.mpr ⟨fun e => left e rfl,mem⟩)
    by_cases bq : b = P.q
    · subst b
      exact (P.second _).mpr (mem_erase.mpr ⟨fun e => right e rfl,mem⟩)
    change P.A b ⬝ᵥ _ = _
    rw [P.rest b bp bq,zero_dotProduct]
  exact ⟨zero,by simp [ratio,zero]⟩

/-- The second mixed equation identifies the two scalar parameters.
For the first row, use mark j in place of mark i when testing the span. -/
theorem proportional (X : Matrix β α K)
    (raw : ∀ s b, s ∈ row P.color b → (s = P.i → b ≠ P.p) →
      (X *ᵥ P.v s) b = P.ratio s b * (X *ᵥ P.v s) (P.donor s)) :
    ∃ c : K, X = c • P.A := by
  let c := (X *ᵥ P.v P.j) P.p / (P.A *ᵥ P.v P.j) P.p
  have atp : (X *ᵥ P.v P.j) P.p = c * (P.A *ᵥ P.v P.j) P.p :=
    (div_mul_cancel₀ _ (P.first_ne (.inr rfl))).symm
  have atq : (X *ᵥ P.v P.j) P.q = c * (P.A *ᵥ P.v P.j) P.q := by
    rw [raw _ _ P.exchange.right (fun _ => P.exchange.colors.symm),
      P.ratio_on_row P.exchange.right,
      show P.donor P.j = P.p by simp [donor,P.exchange.marks.symm],atp,mul_left_comm]
  have agree (b : β) (s : ι) (mem : s ∈ row P.color b) (le : s = P.i → b ≠ P.p) :
      (X *ᵥ P.v s) b = c * (P.A *ᵥ P.v s) b := by
    by_cases rt : s = P.j → b ≠ P.q
    · obtain ⟨zero,ratio⟩ := P.ordinary_zero mem le rt
      rw [raw _ _ mem le,ratio,zero,zero_mul,mul_zero]
    · push Not at rt
      rw [rt.1,rt.2]
      exact atq
  refine ⟨c,?_⟩
  ext b r
  have vanish : X b - c • P.A b = 0 := by
    have van (s : ι) (e : (X *ᵥ P.v s) b = c * (P.A *ᵥ P.v s) b) :
        (X b - c • P.A b) ⬝ᵥ P.v s = 0 := by
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero]
      exact e
    by_cases bp : b = P.p
    · subst b
      have miss : P.j ∉ (row P.color P.p).erase P.i :=
        fun h => P.exchange.cross_right (mem_erase.mp h).2
      apply P.spans (insert P.j ((row P.color P.p).erase P.i))
        (by rw [card_insert_of_notMem miss,card_erase_add_one P.exchange.left,P.sizes])
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact van _ atp
      · exact van _ (agree _ _ (mem_erase.mp hs).2 (fun e => ((mem_erase.mp hs).1 e).elim))
    · exact P.spans (row P.color b) (P.sizes b) _
        (fun s hs => van s (agree b s hs (fun _ => bp)))
  exact congrFun (sub_eq_zero.mp vanish) r

variable {P} {B : Tails K β a}

theorem TailData.test (data : P.TailData B)
    (s : ι) (l : Fin (Fintype.card β - a s) → K) (b : β) (mem : s ∈ row P.color b) :
    (B s *ᵥ l) b = P.ratio s b * (B s *ᵥ l) (P.donor s) :=
  (data.range _ _).mp ⟨l,rfl⟩ b mem

theorem TailData.graph (data : P.TailData B)
    (X : Matrix β α K) (l : ∀ s, Fin (Fintype.card β - a s) → K)
    (h : ∀ s b, s ∈ row P.color b → (s = P.i → b ≠ P.p) →
      (X *ᵥ P.v s + B s *ᵥ l s) b = 0)
    (other : ∀ s, s ≠ P.i → X *ᵥ P.v s + B s *ᵥ l s = 0) :
    ∃ c : K, X = c • P.A := by
  apply P.proportional
  intro s b mem le
  have eq := h s b mem le
  rw [Pi.add_apply,data.test s _ b mem] at eq
  by_cases si : s = P.i
  · obtain ⟨_,zero⟩ := P.ordinary_zero mem le
      (fun sj => (P.exchange.marks (si.symm.trans sj)).elim)
    rw [zero,zero_mul,add_zero] at eq
    rw [eq,zero,zero_mul]
  · have v := congrFun (other s si) (P.donor s)
    rw [Pi.add_apply,Pi.zero_apply] at v
    rw [eq_neg_of_add_eq_zero_left eq,eq_neg_of_add_eq_zero_left v,mul_neg]

end Schubert.Fold.Pattern
