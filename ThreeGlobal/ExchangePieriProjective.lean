module

public import ThreeGlobal.ExchangeOpposite
public import ThreeGlobal.ProfileCentral

/-!
# All projective spaces and the profile gap

At k = 1 the expected lower bound on the common intersection
is one. Any line in it solves the problem. The profile gap gives
uniqueness. Duality gives the case m = 1.
-/

@[expose] public section
namespace ThreePlane.Compute.Pieri

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality

variable {K E ι : Type} [Field K] [Field E] {k m n : ℕ}

/-- Summing upper bounds on codimensions in a common ambient space. -/
theorem common_bound (W : Submodule E (Fin n → E))
    (A : ι → Submodule E (Fin n → E)) (c : ι → ℕ)
    (t : Finset ι) (h : ∀ i ∈ t, finrank E W ≤ finrank E ↥(W ⊓ A i) + c i) :
    finrank E W ≤ finrank E ↥(W ⊓ t.inf A) + ∑ i ∈ t, c i := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.inf_empty,inf_top_eq,Finset.sum_empty,add_zero]
  | @insert i t hi ih =>
    specialize ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have p := h i (Finset.mem_insert_self ..)
    have e := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ A i) (W ⊓ t.inf A)
    have b := Submodule.finrank_mono (show (W ⊓ A i) ⊔ (W ⊓ t.inf A) ≤ W from
      sup_le inf_le_left inf_le_left)
    have eq : (W ⊓ A i) ⊓ (W ⊓ t.inf A) = W ⊓ (A i ⊓ t.inf A) := by
      ext
      simp only [Submodule.mem_inf]
      tauto
    rw [eq] at e
    rw [Finset.inf_insert, Finset.sum_insert hi]
    omega

theorem ambient_bound [Fintype ι] (A : ι → Submodule E (Fin n → E)) (c : ι → ℕ)
    (h : ∀ i, n ≤ finrank E (A i) + c i) :
    n ≤ finrank E ↥(Finset.univ.inf A) + ∑ i, c i := by
  have e := common_bound ⊤ A c Finset.univ (fun i _ => by
    rw [top_inf_eq,finrank_top,finrank_pi,Fintype.card_fin]; exact h i)
  rwa [top_inf_eq,finrank_top,finrank_pi,Fintype.card_fin] at e

variable [Fintype ι] [CharZero K] {a : ι → Fin k → ℕ}

theorem near_eq (s : Shape a n m) (P Q : ↥(solutions (geometricCell K ι n) a m))
    (h : k ≤ finrank (Generic K ι n) ↥(P.val ⊓ Q.val) + 1) : P = Q := by
  have f := (first_eq_iff P P).mpr rfl
  have lo : (profile P Q).1 ≤ k :=
    (Submodule.finrank_mono (show P.val ⊓ Q.val ≤ P.val from inf_le_left)).trans P.property.1.le
  change k ≤ (profile P Q).1 + 1 at h
  exact (first_eq_iff P Q).mp ((congrArg Prod.fst
    (profile_gap s P Q P P (by omega) (by omega))).trans f)

theorem projective (K : Type) [Field K] [CharZero K] {a : ι → Fin 1 → ℕ}
    (s : Shape a n m) : genericDegree K n m a = 1 := by
  let g := geometricCell K ι n
  let A := fun i => steps g a m i 0
  have b := ambient_bound A (fun i => a i 0) (fun i => by
    dsimp only [A]
    rw [steps_dim _ _ s.size,prescribedPivots]
    have := s.size
    have := s.bound i 0
    simp
    omega)
  have ar : ∑ i, a i 0 = m := by simpa only [Fin.sum_univ_one,one_mul] using s.area
  have nz : Finset.univ.inf A ≠ ⊥ := by
    intro bad
    rw [bad,finrank_bot,ar] at b
    have := s.size
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  let H := Submodule.span (Generic K ι n) {x}
  have dim : finrank (Generic K ι n) H = 1 := finrank_span_singleton hne
  have sol : Solution g a m H := by
    refine ⟨dim,fun i r => ?_⟩
    have le : H ≤ A i :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((show Finset.univ.inf A ≤ A i from Finset.inf_le (Finset.mem_univ i)) hx))
    rw [Subsingleton.elim r 0,inf_eq_left.mpr le,dim]
    exact le_rfl
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun P Q => near_eq s P Q (by omega)⟩,⟨⟨H,sol⟩⟩⟩

theorem projective_dual (K : Type) [Field K] [CharZero K] (s : Shape a n 1) :
    genericDegree K n 1 a = 1 :=
  (dual_degree K s.size s.rows s.bound).trans (projective K (transpose_shape s))

end ThreePlane.Compute.Pieri
