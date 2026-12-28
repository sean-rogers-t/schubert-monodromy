module

public import ThreeGlobal.ExchangeLROppositeCover

/-!
# Building and recognizing a solution by its block components

Distinct, separated blocks are independent. One nonzero vector from
each gives the two required Schubert conditions. Conversely every
solution is spanned by such vectors. If a vector of the solution
splits into block components, each component belongs to the solution.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Duality

variable {K E ι : Type} [Field K] [Field E] {n m k : ℕ} {a : ι → Fin k → ℕ}
    {i j t : ι}

private theorem initial {v : Fin k → Fin n → E} (li : LinearIndependent E v)
    (f : Fin k → Fin k) (hf : Function.Injective f) (r : Fin k)
    (A : Submodule E (Fin n → E)) (h : ∀ u ≤ r, v (f u) ∈ A) :
    r.val+1 ≤ finrank E ↥(Submodule.span E (Set.range v) ⊓ A) := by
  let p : Fin (r.val+1) → Fin k := Fin.castLE r.isLt
  have sub : Submodule.span E (Set.range (v ∘ f ∘ p)) ≤
      Submodule.span E (Set.range v) ⊓ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact ⟨Submodule.subset_span ⟨_,rfl⟩,h (p u) (Nat.le_of_lt_succ u.isLt)⟩
  have e := Submodule.finrank_mono sub
  rwa [finrank_span_eq_card (li.comp _ (hf.comp (Fin.castLE_injective _))),
    Fintype.card_fin] at e

private theorem block_hit (P : ↥(solutions (geometricCell K ι n) a m)) (i j : ι) (r : Fin k) :
    ∃ x ∈ block K n m a i j r, x ∈ P.val ∧ x ≠ 0 := by
  let g := geometricCell K ι n
  let A := steps g a m i r
  let B := steps g a m j r.rev
  have eq : (P.val ⊓ A) ⊓ (P.val ⊓ B) = P.val ⊓ (A ⊓ B) := by
    ext x
    simp only [Submodule.mem_inf]
    tauto
  have h := Submodule.finrank_sup_add_finrank_inf_eq (P.val ⊓ A) (P.val ⊓ B)
  have b := Submodule.finrank_mono (show (P.val ⊓ A) ⊔ (P.val ⊓ B) ≤ P.val from
    sup_le inf_le_left inf_le_left)
  rw [P.property.1] at b
  have live : P.val ⊓ (A ⊓ B) ≠ ⊥ := by
    intro zero
    rw [eq, zero, finrank_bot] at h
    have left : r.val+1 ≤ finrank (AlgebraicClosure (CellField K ι n)) ↥(P.val ⊓ A) :=
      P.property.2 i r
    have right : r.rev.val+1 ≤ finrank (AlgebraicClosure (CellField K ι n)) ↥(P.val ⊓ B) :=
      P.property.2 j r.rev
    rw [Fin.val_rev] at right
    omega
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact ⟨x,hx.2,hx.1,ne⟩

theorem solution_components (inj : Function.Injective (assemble (block K n m a i j)))
    (P : ↥(solutions (geometricCell K ι n) a m))
    (z : ∀ r, block K n m a i j r) (h : assemble (block K n m a i j) z ∈ P.val) :
    ∀ r, (z r).val ∈ P.val := by
  choose v hv mem ne using block_hit P i j
  have li := assemble_independent inj hv ne
  have eq : Submodule.span (Generic K ι n) (Set.range v) = P.val := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨r,rfl⟩
      exact mem r
    rw [finrank_span_eq_card li, Fintype.card_fin, P.property.1]
  rw [← eq] at h ⊢
  exact assemble_components inj hv z h

variable [Fintype ι]

theorem solution_of_blocks (s : Shape a n m)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0)
    (inj : Function.Injective (assemble (block K n m a i j)))
    {r₀ : Fin k} (hz : r₀.val = 0) (z : ∀ r, block K n m a i j r)
    (nz : ∀ r, (z r).val ≠ 0)
    (hc : assemble (block K n m a i j) z ∈ steps (geometricCell K ι n) a m t r₀)
    (ne : assemble (block K n m a i j) z ≠ 0) :
    Solution (geometricCell K ι n) a m
      (Submodule.span (Generic K ι n) (Set.range fun r => (z r).val)) := by
  let g := geometricCell K ι n
  let v := fun r => (z r).val
  let H := Submodule.span (Generic K ι n) (Set.range v)
  have li : LinearIndependent (Generic K ι n) v :=
    assemble_independent inj (fun r => (z r).property) nz
  have dim : finrank (Generic K ι n) H = k :=
    (finrank_span_eq_card li).trans (Fintype.card_fin k)
  refine ⟨dim,fun l r => ?_⟩
  by_cases il : l = i
  · subst l
    exact initial li id Function.injective_id r _ fun u le =>
      steps_mono g a s.rows s.bound i le (z u).property.1
  by_cases jl : l = j
  · subst l
    apply initial li Fin.revPerm Fin.revPerm.injective r
    intro u le
    apply steps_mono g a s.rows s.bound j le
    have h := (z u.rev).property.2
    rw [Fin.rev_rev] at h
    exact h
  by_cases tl : l = t
  · subst l
    by_cases er : 0 < r.val
    · exact empty_step g s.size dim _ _ (row r er)
    have e : r = r₀ := Fin.ext (by omega)
    subst r
    have live : H ⊓ steps g a m t r₀ ≠ ⊥ := by
      intro bad
      have mem : assemble (block K n m a i j) z ∈ H ⊓ steps g a m t r₀ :=
        ⟨by
          change (∑ r, v r) ∈ Submodule.span (Generic K ι n) (Set.range v)
          apply Submodule.sum_mem
          exact fun r _ => Submodule.subset_span ⟨r,rfl⟩, hc⟩
      rw [bad, Submodule.mem_bot] at mem
      exact ne mem
    rw [hz, zero_add]
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp live)
  exact empty_step g s.size dim _ _ (other l il jl tl r)

end ThreePlane.Compute.Opposite
