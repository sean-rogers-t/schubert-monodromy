module

public import ThreeGlobal.ExchangeLocalCode
public import ThreeGlobal.ExchangeJohnsonTriangle
public import ThreeGlobal.ExchangeNumberOrbit

/-! The transitive strict thresholds are exactly the initial
distances of the successive layers, among attained positive distances. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] [Fintype Λ]
    {π : G →* Perm Ω} {q : Q →* Perm I} {z : Ω → Ω → ℕ} {w : I → I → ℕ}
    {xs : List (ℕ × ℕ)} {j r v : ℕ} {e : Ω ≃ I × Subsets Λ j}

theorem older (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (hi : 2*j ≤ Fintype.card Λ) (hr : 0 < r) (h : Marks w r v) :
    Marks (stepNumber e w) (j+r) v := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (show j ≤ (univ : Finset Λ).card by
    rw [card_univ]; omega)
  have onto : Function.Surjective fun x => (e x).1 :=
    fun i => ⟨e.symm (i,⟨t,ht⟩),by simp⟩
  refine project onto (fun x y => ?_) (fun x y => ?_) h <;>
    have he := exchanges_le e x y <;> have hz := a.zero (e x).1 (e y).1 <;>
    rw [stepNumber] <;> split_ifs with hxy <;> first | omega | (have := hz.mpr hxy; omega)

theorem interior (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j)
    (hi : 2*j ≤ Fintype.card Λ) (hr : 2 ≤ r) (top : r ≤ j) :
    Marks (stepNumber e w) r 0 := by
  obtain ⟨i⟩ := a.tower.full.nonempty
  obtain ⟨x,y,z,h₁,h₂,h₃⟩ := johnson_triangle hi hr top
  rw [Marks,ite_eq_left rfl]
  intro h
  have contradict := h (e.symm (i,x)) (e.symm (i,y)) (e.symm (i,z))
  simp only [stepNumber,apply_symm_apply,ite_true,exchanges] at contradict
  exact h₃.not_lt (contradict h₁ h₂)

omit [Fintype Λ] in
theorem nearest (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) (lo : 1 ≤ j)
    (t : ℕ) :
    Clique (stepNumber e w) 1 t ↔
      ∃ f : Fin t → Subsets Λ j, ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1 := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => (e (f i)).2,fun i l h => ?_⟩
    have one := hf i l h
    have same := (step_le_iff a e (f i) (f l)).mp (one.le.trans lo)
    rw [stepNumber,ite_eq_left same] at one
    exact one
  obtain ⟨i⟩ := a.tower.full.nonempty
  rintro ⟨f,hf⟩
  refine ⟨fun l => e.symm (i,f l),fun u v h => ?_⟩
  simpa only [stepNumber,apply_symm_apply,ite_true,exchanges] using hf u v h

theorem first_closed (a : Numbering π xs z) : Closed z 1 := by
  intro x y v xy yv
  rw [(a.zero x y).mp (by omega)]
  exact yv

theorem bounds (a : Numbering π xs z) : ∀ x ∈ xs, 1 ≤ x.2 ∧ x.2 ≤ x.1 := by
  induction a with
  | point _ => simp
  | layer _ lo hi _ ih => exact List.forall_mem_cons.mpr ⟨⟨lo,show _ ≤ _ by dsimp; omega⟩,ih⟩

theorem length (a : Numbering π xs z) : (code xs).length = offDiagonal xs := by
  induction a with
  | point _ => rfl
  | layer prev lo _ _ ih =>
    simp only [code,List.length_cons,List.length_append,List.length_replicate,ih,
      offDiagonal,List.map_cons,List.sum_cons]
    omega

end ThreePlane.Exchange.Wreath.Local
