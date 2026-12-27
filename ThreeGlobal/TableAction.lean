module

public import ThreeGlobal.TableRational

/-!
# Complete labelings, permutation tests and invariant partitions

All ranks are preserved. Pair ranks alone characterize the orbit
on each ordered pair, and therefore they already force preservation
of each invariant equivalence. The converse for single permutations
simultaneously on all points is a separate geometric assertion.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

theorem intersection_invariant (σ : Galois K ι n) (p : I → Points K ι n m a)
    (S : Finset I) :
    ranksOf ((geometricAction K n m a σ) ∘ p) S = ranksOf p S := by
  classical
  have e : conjugatePlane σ (S.inf fun i => (p i).val) =
      S.inf (fun i => conjugatePlane σ (p i).val) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty,Finset.inf_empty]
      ext x
      rw [mem_conjugatePlane]
      simp
    | @insert i S _ ih => rw [Finset.inf_insert,Finset.inf_insert,conjugatePlane_inf,ih]
  change finrank (Generic K ι n) ↥(S.inf fun i => conjugatePlane σ (p i).val) = _
  rw [← e,conjugatePlane_finrank]
  rfl

def preserves (D : I → I → ℕ) (r : Finset I → ℕ) (π : Equiv.Perm I) : Prop :=
  (∀ i j, D (π i) (π j) = D i j) ∧ ∀ S, r (S.map π.toEmbedding) = r S

theorem necessary (p : I → Points K ι n m a) (π : Equiv.Perm I)
    (σ : Galois K ι n) (h : ∀ i, geometricAction K n m a σ (p i) = p (π i)) :
    preserves (pattern p) (ranksOf p) π := by
  constructor
  · intro i j
    unfold pattern
    rw [← h,← h,invariant]
  intro S
  have he : (p ∘ π.toEmbedding) = geometricAction K n m a σ ∘ p := funext fun i => (h i).symm
  have e : ranksOf p (S.map π.toEmbedding) = ranksOf (p ∘ π.toEmbedding) S := by
    unfold ranksOf
    rw [Finset.inf_map]
    rfl
  rw [e,he,intersection_invariant]

variable [Fintype ι] [CharZero K]

/-- When the number of labels equals the degree, a valid table separating
the labels enumerates the whole Schubert fiber, without repetitions. -/
theorem enumeration_iff [Finite I] [Finite J] (s : Shape a n m)
    (hd : Nat.card I = Nat.card (Points K ι n m a)) (D : I → I → ℕ)
    (S : J → Finset I) (r : J → ℕ) :
    (Occurs ℚ n m a D S r ∧ ∀ i j, D i j = k → i = j) ↔
      ∃ p : I ≃ Points K ι n m a, pattern p = D ∧ ∀ j, ranksOf p (S j) = r j := by
  rw [rational_test K s]
  constructor
  · rintro ⟨⟨p,rfl,hr⟩,hsep⟩
    have hi : Function.Injective p := fun i j h =>
      hsep _ _ ((first_eq_iff _ _).mpr h)
    let _ : Finite (Points K ι n m a) := (geometric_cell_finite K s).1
    exact ⟨Equiv.ofBijective p ((Nat.bijective_iff_injective_and_card p).mpr ⟨hi,hd⟩),
      rfl,hr⟩
  rintro ⟨p,rfl,h⟩
  exact ⟨⟨p,rfl,h⟩,fun i j he => p.injective ((first_eq_iff _ _).mp he)⟩

theorem preserves_blocks (s : Shape a n m) (p : I → Points K ι n m a)
    (π : Equiv.Perm I) (h : ∀ i j, pattern p (π i) (π j) = pattern p i j)
    (B : Setoid (Points K ι n m a)) (hB : Invariant B) (i j : I) :
    B.r (p (π i)) (p (π j)) ↔ B.r (p i) (p j) := by
  rw [← encoded_iff s hB,← encoded_iff s hB]
  change pattern p (π i) (π j) ∈ encoded B ↔ pattern p i j ∈ encoded B
  rw [h]

end ThreePlane.Tables
