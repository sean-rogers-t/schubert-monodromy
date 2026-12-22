module

public import Schubert.PenAvoidPrincipal
public import Schubert.DenseFrameRank

@[expose] public section

/-! # Principal frames have full column rank

Omit a row containing a variable from the relation generator. The
other rows of every frame are algebraically independent. A square
minor remains whenever the frame has strictly fewer columns than rows.
-/

noncomputable section
namespace Schubert.PenAvoid
open FrameMap FrameInputs Elimination Matrix

universe u
variable {k K α β ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype β] {a : ι → ℕ}

private def row : TgtIdx α β a → α ⊕ β
  | .inl (_,r) => .inr r
  | .inr (.inl (_,r)) => .inl r
  | .inr (.inr (.inl ⟨_,r,_⟩)) => .inl r
  | .inr (.inr (.inr ⟨_,r,_⟩)) => .inr r

private def slot (i : ι) :
    (α ⊕ β) × Option (Fin (Fintype.card β - a i)) → TgtIdx α β a
  | (.inl r,none) => .inr (.inl (i,r))
  | (.inl r,some j) => .inr (.inr (.inl ⟨i,r,j⟩))
  | (.inr r,none) => .inl (i,r)
  | (.inr r,some j) => .inr (.inr (.inr ⟨i,r,j⟩))

private theorem slot_inj (i : ι) : Function.Injective (slot (α := α) (β := β) (a := a) i) := by
  rintro ⟨(r|r),(_|j)⟩ ⟨(s|s),(_|l)⟩ h <;> simp_all [slot]

private theorem slot_row (i : ι) (r : α ⊕ β) (j : Option (Fin (Fintype.card β - a i))) :
    row (slot (a := a) i (r,j)) = r := by
  cases r <;> cases j <;> rfl

private def vec {d : ℕ} (u : K × (Fin d → K)) : Option (Fin d) → K
  | none => u.1
  | some j => u.2 j

private theorem minor_mul (i : ι)
    (s : Option (Fin (Fintype.card β - a i)) → α ⊕ β)
    (y : Target K α β (fun l => Fintype.card β - a l))
    (u : K × (Fin (Fintype.card β - a i) → K)) :
    (Matrix.of fun p q => tEquiv (a := a) y (slot (a := a) i (s p,q))) *ᵥ vec u =
      fun p => Sum.elim (frame y i u).1 (frame y i u).2 (s p) := by
  rcases u with ⟨c,t⟩
  funext p
  rw [mulVec, dotProduct, Fintype.sum_option,frame_apply]
  simp only [Matrix.of_apply]
  cases s p with
  | inl r =>
      change y.2.1 i r * c + (∑ j, y.2.2.1 i r j * t j) = c * y.2.1 i r + _
      rw [mul_comm _ c]
      rfl
  | inr r =>
      change y.1 i r * c + (∑ j, y.2.2.2 i r j * t j) = c * y.1 i r + _
      rw [mul_comm _ c]
      rfl

theorem principal_frame_injective [Fintype α] (hk : 0 < Fintype.card α)
    (pos : ∀ i, 0 < a i) (hm : 0 < Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : Principal k (tEquiv (a := a) y)) (i : ι) :
    Function.Injective (frame y i) := by
  classical
  let C := Option (Fin (Fintype.card β - a i))
  have : Nonempty α := Fintype.card_pos_iff.mp hk
  obtain ⟨r,hr⟩ := omit_row (σ := C × C) hy row
  have size : Fintype.card C ≤ Fintype.card {j : α ⊕ β // j ≠ r} := by
    rw [Fintype.card_subtype_compl (fun j => j = r),Fintype.card_subtype_eq,Fintype.card_sum]
    simp only [C,Fintype.card_option,Fintype.card_fin]
    have := pos i
    omega
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le size
  let f : C → α ⊕ β := fun j => (s j).val
  let e : C × C → TgtIdx α β a := fun p => slot (a := a) i (f p.1,p.2)
  have he : Function.Injective e := by
    intro p q h
    have h' := slot_inj (a := a) i h
    have hs := congrArg Prod.snd h'
    exact Prod.ext (s.injective (Subtype.ext (congrArg Prod.fst h'))) hs
  have ind := hr e he (fun p => by
    unfold e
    rw [slot_row]
    exact (s p.1).property)
  let M := Matrix.of fun p q => tEquiv (a := a) y (e (p,q))
  have inj := Matrix.mulVec_injective_of_det_ne_zero (independent_det M ind)
  intro x z eq
  have ev : vec x = vec z := by
    apply inj
    dsimp only [M,e]
    rw [minor_mul i f y,minor_mul i f y,eq]
  exact Prod.ext (congrFun ev none) (funext fun j => congrFun ev (some j))

end Schubert.PenAvoid
