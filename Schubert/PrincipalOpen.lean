module

public import Schubert.MarkedCover
public import Schubert.AtlasIncidence

@[expose] public section

/-!
# The entire marked fiber over a frame with principal relation ideal

Combining primitive univariate equations and the finite covering by
permutations gives geometric finiteness, even for a height-one frame.
This places the associated field point in the actual maximal finite open.
-/

noncomputable section
namespace Schubert.Elimination
open FrameMap FrameInputs Reindex Global Intrinsic AlgebraicGeometry

universe u

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem finite_marked [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : Principal k (tEquiv (a := a) y)) :
    Finite (Marked (Fintype.card α) (planes y)) := by
  classical
  let P := Equiv.Perm (α ⊕ β)
  let Q := Cols (fun i => Fintype.card β - a i)
  let Fiber (p : P) (q : Q) := {z : SFrame K α β a // forget z = rearrange y p q}
  have hf (p : P) (q : Q) : Finite (Fiber p q) := by
    apply finite_framed (k := k) hk hm cap total
    rw [permute_target]
    exact hy.reindex _
  let U := Σ p : P, Σ q : Q, Fiber p q
  have ex (M : Family y) : ∃ s : U, Presents y M s.1 s.2.1 s.2.2.val := by
    obtain ⟨p,q,z,h⟩ := presents y M
    exact ⟨⟨p,q,⟨z,h.1⟩⟩,h⟩
  choose g hg using ex
  have inj : Function.Injective g := by
    intro M N e
    have h := hg M
    rw [e] at h
    exact h.unique (hg N)
  exact Finite.of_injective g inj

omit [Fintype α] [Fintype ι] in
theorem target_extension (y : Target K α β (fun i => Fintype.card β - a i))
    (E : Type*) [Field E] [Algebra K E] :
    tEquiv (a := a) (mapTarget E y) = fun i => algebraMap K E (tEquiv (a := a) y i) := by
  funext j
  rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

theorem finite_after_extension [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : Principal k (tEquiv (a := a) y))
    (E : Type*) [Field E] [Algebra K E] :
    Finite (Marked (Fintype.card α) (planes (mapTarget E y))) := by
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' rfl
  apply finite_marked (k := k) hk hm cap total
  rw [target_extension]
  exact hy.extend E

section Scheme

variable {K α β ι : Type u} [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- Over a point represented by independent input frame coordinates or by
a single relation, the actual projection is finite on a neighborhood. -/
theorem in_finite_open [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (hy : Principal k (tEquiv (a := a) y)) :
    (((Atlas.incidenceModel α β (Model.inputRanks α β a)).target ↧K).symm
      (inputPoints y inj)) (IsLocalRing.closedPoint K) ∈
        Atlas.finiteOpen α β (Model.inputRanks α β a) := by
  apply ((Atlas.finite_open α β (Model.inputRanks α β a) (by omega)).2.2 K _).mpr
  rw [input_extension]
  apply (finite_marked_iff _ _).mp
  exact finite_after_extension hk hm cap total y hy _

end Scheme
end Schubert.Elimination
