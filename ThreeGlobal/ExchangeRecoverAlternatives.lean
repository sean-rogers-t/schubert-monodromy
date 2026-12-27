module

public import ThreeGlobal.ExchangeRecoverPacking
public import ThreeGlobal.ExchangeRecoverSchubert

/-!
# Counting the ambiguity and realizing every possibility

Count distinct lists, which classify full permutation images up to
relabeling. In the expanded list each contiguous (2,1),(3,1) gives one
binary choice. Every resulting alternative occurs for ordinary
Schubert problems on both solution and incidence actions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv ThreePlane.Frame ThreePlane.Bridge

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {xs ys : List (ℕ × ℕ)}

theorem expandSix_parameters (xs : List (ℕ × ℕ)) :
    (∀ z ∈ expandSix xs, 1 ≤ z.2 ∧ 2*z.2 ≤ z.1) ↔
      (∀ z ∈ xs, 1 ≤ z.2 ∧ 2*z.2 ≤ z.1) := by
  induction xs with
  | nil => simp [expandSix]
  | cons a xs ih =>
    by_cases h : a = (4,2)
    · subst a
      rw [expandSix,ite_eq_left rfl]
      simp only [List.forall_mem_cons,ih]
      simp
    simp only [expandSix,ite_eq_right h,List.forall_mem_cons,ih]

/-- All full tower lists admitting an identification of raw orbitals
with those of a given action. -/
def Alternative (π : G →* Perm Ω) (ys : List (ℕ × ℕ)) : Prop :=
  ∃ (H Ψ : Type) (_ : Group H) (ρ : H →* Perm Ψ), Tower ρ ys ∧ ∃ f, PairData π ρ f

theorem Tower.alternative_iff (t : Tower π xs) :
    Alternative π ys ↔ expandSix ys = expandSix xs := by
  constructor
  · rintro ⟨_,_,_,_,b,h⟩
    exact ((t.pairData_iff b).mp h).symm
  intro eq
  have valid := (expandSix_parameters xs).mpr t.parameters
  rw [← eq] at valid
  obtain ⟨_,_,_,_,b⟩ := tower_exists ys ((expandSix_parameters ys).mp valid)
  exact ⟨_,_,_,_,b,(t.pairData_iff b).mpr eq.symm⟩

theorem Tower.alternative_count (t : Tower π xs) :
    Nat.card {ys // Alternative π ys} = 2 ^ ambiguityCount (expandSix xs) := by
  let f : {ys // Alternative π ys} ≃ Packings (expandSix xs) :=
    (Equiv.refl _).subtypeEquiv (fun _ => t.alternative_iff)
  exact (Nat.card_congr f).trans (Packings.count (expandSix_reduced _))

theorem Alternative.realizable (h : Alternative π ys) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        Tower (geometricAction K n m a) ys ∧ Tower (incidenceAction K n m a) ys ∧
        (∃ f, PairData π (geometricAction K n m a) f) ∧
        ∃ f, PairData π (incidenceAction K n m a) f := by
  obtain ⟨_,_,_,_,t,f,hf⟩ := h
  obtain ⟨ι,_,n,m,k,a,s,hk,hm,hp,all⟩ := realize_list t.parameters
  refine ⟨ι,inferInstance,n,m,k,a,s,hk,hm,hp,fun K _ _ _ => ?_⟩
  obtain ⟨u,v⟩ := all K
  obtain ⟨_,hu⟩ := t.same_of_eq u rfl
  obtain ⟨_,hv⟩ := t.same_of_eq v rfl
  exact ⟨u,v,⟨_,hf.trans (.of_same hu)⟩,_,hf.trans (.of_same hv)⟩

end ThreePlane.Exchange.Wreath
