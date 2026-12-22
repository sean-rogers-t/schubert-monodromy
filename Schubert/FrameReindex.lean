module

public import Schubert.PermuteGraphRows
public import Schubert.PrincipalFrames

@[expose] public section

/-! # Changing the graph and the marked pivots without losing genericity

Each choice reorders the target coordinates by a genuine permutation.
This retains the relation hypothesis even at a divisor point.
-/

noncomputable section
namespace Schubert.Reindex
open FrameMap FrameInputs Elimination

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}

abbrev Cols (d : ι → ℕ) := ∀ i, Equiv.Perm (Option (Fin (d i)))

def col (y : Target K α β d) (i : ι) :
    Option (Fin (d i)) → (α → K) × (β → K)
  | none => (y.2.1 i,y.1 i)
  | some j => (fun l => y.2.2.1 i l j,fun r => y.2.2.2 i r j)

def rearrange (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d) :
    Target K α β d :=
  (fun i => (Reindex.rows K p (col y i (q i none))).2,
    fun i => (Reindex.rows K p (col y i (q i none))).1,
    fun i => Matrix.of fun l j => (Reindex.rows K p (col y i (q i (some j)))).1 l,
    fun i => Matrix.of fun l j => (Reindex.rows K p (col y i (q i (some j)))).2 l)

theorem col_rearrange (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (i : ι) (j : Option (Fin (d i))) :
    col (rearrange y p q) i j = Reindex.rows K p (col y i (q i j)) := by
  cases j <;> rfl

theorem frame_combo (y : Target K α β d) (i : ι) (u : Option (Fin (d i)) → K) :
    frame y i (u none, fun j => u (some j)) = ∑ j, u j • col y i j := by
  rw [Fintype.sum_option]
  apply Prod.ext <;> funext r <;>
    simp [frame_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, col,
      Matrix.mulVec, dotProduct, mul_comm]

theorem rearrange_combo (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (i : ι) (u : Option (Fin (d i)) → K) :
    frame (rearrange y p q) i (u (q i none), fun j => u (q i (some j))) =
      Reindex.rows K p (frame y i (u none, fun j => u (some j))) := by
  refine (frame_combo _ i (u ∘ q i)).trans ?_
  rw [frame_combo _ i u, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (q i)]
  exact Finset.sum_congr rfl fun j _ => by rw [col_rearrange, map_smul]; rfl

section Coordinates

variable [Fintype β] (α β) {a : ι → ℕ}

def pack (a : ι → ℕ) :
    (Σ i, Option (Fin (Fintype.card β - a i)) × (α ⊕ β)) ≃ TgtIdx α β a where
  toFun
    | ⟨i,none,.inl l⟩ => .inr (.inl (i,l))
    | ⟨i,none,.inr r⟩ => .inl (i,r)
    | ⟨i,some j,.inl l⟩ => .inr (.inr (.inl ⟨i,l,j⟩))
    | ⟨i,some j,.inr r⟩ => .inr (.inr (.inr ⟨i,r,j⟩))
  invFun
    | .inl (i,r) => ⟨i,none,.inr r⟩
    | .inr (.inl (i,l)) => ⟨i,none,.inl l⟩
    | .inr (.inr (.inl ⟨i,l,j⟩)) => ⟨i,some j,.inl l⟩
    | .inr (.inr (.inr ⟨i,r,j⟩)) => ⟨i,some j,.inr r⟩
  left_inv x := by rcases x with ⟨i, _ | _, _ | _⟩ <;> rfl
  right_inv x := by rcases x with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

variable {α β}
theorem packed (y : Target K α β (fun i => Fintype.card β - a i))
    (i : ι) (j : Option (Fin (Fintype.card β - a i))) (r : α ⊕ β) :
    tEquiv (a := a) y (pack α β a ⟨i,j,r⟩) = coord (col y i j) r := by
  cases j <;> cases r <;> rfl

def permute (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) :
    Equiv.Perm (TgtIdx α β a) :=
  (pack α β a).symm.trans ((Equiv.sigmaCongrRight fun i => (q i).prodCongr p).trans
    (pack α β a))

theorem permute_target (y : Target K α β (fun i => Fintype.card β - a i))
    (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i)) :
    tEquiv (a := a) (rearrange y p q) = tEquiv (a := a) y ∘ permute (a := a) p q := by
  funext x
  obtain ⟨⟨i,j,r⟩,rfl⟩ := (pack α β a).surjective x
  rw [packed, col_rearrange, coord_rows, Function.comp_apply, permute,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (packed y i (q i j) (p r)).symm

end Coordinates
end Schubert.Reindex
