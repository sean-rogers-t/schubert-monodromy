module

public import ThreeGlobal.ExchangeLROppositeLines
public import ThreeGlobal.ExchangeOppositeSmall

/-!
# The three-factor Pieri degree in every rank

Take two arbitrary partitions, a third with a single row, and any
number of empty factors. A generic solution exists exactly when the
difference of the complement of the second partition and the first
is a horizontal strip. In this case the solution is unique.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Duality

variable {ι : Type} [Fintype ι] {n m k : ℕ} {a : ι → Fin k → ℕ} {i j t : ι}

private theorem strip_area (s : Shape a n m)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0)
    {r₀ : Fin k} (hz : r₀.val = 0) :
    (∑ r, (a i r + a j r.rev)) + a t r₀ = k*m := by
  classical
  have ar : (∑ l ∈ ({i,j,t} : Finset ι), ∑ r, a l r) = k*m := by
    rw [← s.area]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact Finset.sum_eq_zero fun r _ => other l h.1 h.2.1 h.2.2 r
  have last : ∑ r, a t r = a t r₀ := by
    apply Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ _)
    exact fun r _ ne => row r (by omega)
  rw [Finset.sum_insert (by simp [hij,hit]), Finset.sum_pair hjt, last, ← add_assoc] at ar
  rw [Finset.sum_add_distrib]
  exact (congrArg (fun x => (∑ r, a i r) + x + a t r₀)
    (Equiv.sum_comp Fin.revPerm (a j))).trans ar

private theorem block_total (K : Type) [Field K] (s : Shape a n m)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0)
    (fit : ∀ r, a i r + a j r.rev ≤ m)
    {r₀ : Fin k} (hz : r₀.val = 0) :
    (∑ r, finrank (Generic K ι n) (block K n m a i j r)) +
      prescribedPivots m (a t) r₀ = n+1 := by
  have d := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    (fun r _ => block_rank K s hij fit r)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_succ] at d
  have := strip_area s hij hit hjt row other hz
  have := s.bound t r₀
  have := s.size
  rw [prescribedPivots, hz]
  omega

private theorem no_solution (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0)
    {r₀ : Fin k} (hz : r₀.val = 0) (fail : ¬ Horizontal m (a i) (a j)) :
    genericDegree K n m a = 0 := by
  by_cases fit : ∀ r, a i r + a j r.rev ≤ m
  swap
  · push Not at fit
    obtain ⟨r,h⟩ := fit
    exact obstructed K s.size hij r h
  refine Nat.card_eq_zero.mpr (.inl ⟨fun P => ?_⟩)
  have live : P.val ⊓ steps (geometricCell K ι n) a m t r₀ ≠ ⊥ := by
    intro zero
    have r := P.property.2 t r₀
    rw [zero, finrank_bot] at r
    omega
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  have h := solution_le_blocks s hij (by omega) P hx.1
  have inj := direct_of_meeting (stable_block K hit hjt)
    (block_total K s hij hit hjt row other fit hz) h hx.2 ne
  exact fail ⟨fit,gap_of_direct s inj⟩

private theorem one_solution (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0)
    {r₀ : Fin k} (hz : r₀.val = 0) (ok : Horizontal m (a i) (a j)) :
    genericDegree K n m a = 1 := by
  let W := block K n m a i j
  let C := steps (geometricCell K ι n) a m t r₀
  have stable : ∀ r, Stable t (W r) := stable_block K hit hjt
  have total := block_total K s hij hit hjt row other ok.1 hz
  have bound : prescribedPivots m (a t) r₀ ≤ n := by
    have := s.size
    unfold prescribedPivots
    omega
  have inj := direct_blocks K s hij ok.2
  have line : finrank (Generic K ι n) ↥((⨆ r, W r) ⊓ C) = 1 :=
    meeting_line stable total bound inj
  have live : (⨆ r, W r) ⊓ C ≠ ⊥ := by
    intro zero
    rw [zero, finrank_bot] at line
    contradiction
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  have lift : x ∈ (assemble W).range := by rw [range_assemble]; exact hx.1
  obtain ⟨z,rfl⟩ := lift
  have pos (r : Fin k) : 0 < finrank (Generic K ι n) (W r) := by
    have h := block_rank K s hij ok.1 r
    have := ok.1 r
    unfold W
    omega
  have nz := meeting_components stable total pos z hx.2 ne
  have sol := solution_of_blocks s row other inj hz z nz hx.2 ne
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨_,sol⟩,fun P => Subtype.ext ?_⟩
  have cover : P.val ≤ ⨆ r, W r := solution_le_blocks s hij (by omega) P
  have eq : P.val ⊓ C = (⨆ r, W r) ⊓ C := by
    refine Submodule.eq_of_le_of_finrank_le (inf_le_inf_right C cover) ?_
    change finrank (Generic K ι n) ↥((⨆ r, W r) ⊓ C) ≤ finrank (Generic K ι n) ↥(P.val ⊓ C)
    rw [line]
    exact le_trans (Nat.le_add_left 1 r₀.val) (P.property.2 t r₀)
  have mem : assemble W z ∈ P.val ⊓ C := by rw [eq]; exact hx
  have all := solution_components inj P z mem.1
  symm
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) (sol.1.trans P.property.1.symm)
  rintro _ ⟨r,rfl⟩
  exact all r

/-- The arbitrary-rank three-factor Pieri rule for independent flags.
Distinct labels need not carry distinct partitions. All labels outside
the distinguished triple may be retained with empty partitions. -/
theorem triple (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (row : ∀ r : Fin k, 0 < r.val → a t r = 0)
    (other : ∀ l, l ≠ i → l ≠ j → l ≠ t → ∀ r, a l r = 0) :
    genericDegree K n m a = if Horizontal m (a i) (a j) then 1 else 0 := by
  by_cases hk : 0 < k
  · let r₀ : Fin k := ⟨0,hk⟩
    split
    next h => exact one_solution K s hij hit hjt row other (r₀ := r₀) rfl h
    next h => exact no_solution K s hij hit hjt row other (r₀ := r₀) rfl h
  have vac (r : Fin k) : False := hk (Nat.zero_lt_of_lt r.isLt)
  have h : Horizontal m (a i) (a j) :=
    ⟨fun r => (vac r).elim,fun r => (vac r).elim⟩
  rw [ite_eq_left h]
  apply small K s (fun _ _ _ r => (vac r).elim)
  have e : support a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => by
    obtain ⟨r,_⟩ := mem_support.mp h
    exact vac r
  simp [e]

end ThreePlane.Compute.Opposite
