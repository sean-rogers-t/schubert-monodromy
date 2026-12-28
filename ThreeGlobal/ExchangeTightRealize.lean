module

public import ThreeGlobal.ExchangeAlgorithmWrapLabels
public import ThreeGlobal.ExchangeRecoverSchubert

/-!
# Realization at minimal height and prescribed width

Each extension adds two copies of the subset size to the height,
two copies of its complement to the width, and four nonempty labels.
Start with a zero-plane problem whose width absorbs the prescribed
surplus. The resulting height attains the lower bound of
`Tower.profile_bound`.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality
open ThreePlane.Exchange.Algorithm.Extension

/-- Total width used by the four-rectangle extensions. -/
def cost (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun x => 2 * (x.1 - x.2)).sum

theorem cost_append (xs ys : List (ℕ × ℕ)) : cost (xs ++ ys) = cost xs + cost ys := by
  simp [cost]

variable {xs : List (ℕ × ℕ)} {m : ℕ}

/-- The same partitions realize both actions over every allowed field.
The empty list uses zero rows and no labels, with arbitrary width. -/
theorem realize_tight (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1) (wide : cost xs ≤ m) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (a : ι → Fin (2 * offDiagonal xs) → ℕ),
      Shape a (2 * offDiagonal xs + m) m ∧ Fintype.card ι = 4 * xs.length ∧
      (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (C : Type) [Field C] [CharZero C] [IsAlgClosed C],
        Tower (geometricAction C (2 * offDiagonal xs + m) m a) xs ∧
        Tower (incidenceAction C (2 * offDiagonal xs + m) m a) xs := by
  induction xs using List.reverseRecOn generalizing m with
  | nil =>
    let a : Fin 0 → Fin 0 → ℕ := fun i => i.elim0
    have s : Shape a (0+m) m :=
      ⟨rfl,fun i => i.elim0,fun i => i.elim0,by simp⟩
    refine ⟨Fin 0,inferInstance,a,s,by simp,fun i => i.elim0,fun C _ _ _ => ?_⟩
    have t : Tower (geometricAction C (0+m) m a) [] := by
      refine .point ⟨⟨⊥,Submodule.finrank_eq_zero.mpr rfl,fun i => i.elim0⟩,?_⟩
      exact fun X => Subtype.ext (Submodule.finrank_eq_zero.mp X.property.1)
    exact ⟨t,(incidence_tower_iff C s).mpr t⟩
  | append_singleton ys x ih =>
    obtain ⟨N,j⟩ := x
    have ⟨lo,hi⟩ : 1 ≤ j ∧ 2*j ≤ N := valid (N,j) (by simp)
    rw [cost_append,show cost [(N,j)] = 2*(N-j) by simp [cost]] at wide
    let w := m - 2*(N-j)
    have enough : cost ys ≤ w := by unfold w; omega
    obtain ⟨ι,_,a,s,card,active,all⟩ :=
      ih (fun z hz => valid z (List.mem_append_left _ hz)) enough
    have height : 2 * offDiagonal (ys ++ [(N,j)]) = 2 * offDiagonal ys + (j+j) := by
      simp [offDiagonal]
      omega
    have width : Realize.width w N j = m := by unfold Realize.width w; omega
    have dim : 2 * offDiagonal ys + w + (N+N) = 2 * offDiagonal ys + (j+j) + m := by
      unfold w
      omega
    have next := Realize.shape s (show j ≤ N by omega)
    rw [width,dim] at next
    rw [height]
    refine ⟨Fin 4 ⊕ ι,inferInstance,Realize.parts a w N j,next,?_,?_,fun C _ _ _ => ?_⟩
    · rw [Fintype.card_sum,Fintype.card_fin,card,List.length_append,List.length_singleton]
      omega
    · rintro (i|i)
      · refine ⟨⟨0,by omega⟩,?_⟩
        rw [Realize.parts,Sum.elim_inl,Realize.outer]
        split <;> rw [Realize.rectangle] <;> dsimp only <;> split <;> omega
      obtain ⟨t,ht⟩ := active i
      exact ⟨Fin.castAdd (j+j) t,by simpa [Realize.parts,Realize.pad] using ht⟩
    have g := tower_wrap s (all C).1 lo hi
    rw [width,dim] at g
    exact ⟨g,(incidence_tower_iff C next).mpr g⟩

/-- Fixed finite ordinals let two realizations share the very same label type. -/
theorem realize_tight_fin (valid : ∀ x ∈ xs, 1 ≤ x.2 ∧ 2*x.2 ≤ x.1) (wide : cost xs ≤ m) :
    ∃ a : Fin (4 * xs.length) → Fin (2 * offDiagonal xs) → ℕ,
      Shape a (2 * offDiagonal xs + m) m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (C : Type) [Field C] [CharZero C] [IsAlgClosed C],
        Tower (geometricAction C (2 * offDiagonal xs + m) m a) xs ∧
        Tower (incidenceAction C (2 * offDiagonal xs + m) m a) xs := by
  obtain ⟨ι,_,a,s,card,active,all⟩ := realize_tight valid wide
  let e : ι ≃ Fin (4 * xs.length) := Fintype.equivFinOfCardEq card
  let b := a ∘ e.symm
  have same (i) : b (e i) = a i := by simp [b]
  have s' : Shape b (2 * offDiagonal xs + m) m := by
    refine ⟨rfl,fun i => s.rows (e.symm i),fun i => s.bound (e.symm i),?_⟩
    rw [← s.area]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [same]).symm
  refine ⟨b,s',fun i => active (e.symm i),fun C _ _ _ => ?_⟩
  obtain ⟨_,h⟩ := relabel C s s' e same
  have g := (all C).1.transfer h
  exact ⟨g,(incidence_tower_iff C s').mpr g⟩

end ThreePlane.Exchange.Wreath.Local
