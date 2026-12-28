module

public import ThreeGlobal.ExchangeGenericTower

/-!
# Monodromy from a histogram of ordered pairs

The bin at zero counts solutions. Every other bin is the common row
multiplicity times the degree, including the empty bins. Divide by
the diagonal and drop zeros in order, retaining repeated valencies.

Only the histogram-to-tower step is executable here. The input counts
are specified by cardinalities of sets of geometric points.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover
open ThreePlane.Duality ThreePlane.Pair ThreePlane.Place

/-- Divide the off-diagonal bins by the diagonal, skipping the zeros.
Distances increase from one to `k`. Equal positive counts stay separate. -/
def pairValencies (k : ℕ) (C : ℕ → ℕ) : List ℕ :=
  ((List.range k).map fun i => C (i+1) / C 0).filter (· != 0)

/-- Decode an ordered-pair histogram. For a genuine histogram, `none`
means degree zero and `some []` means degree one. -/
def decodePairs (k : ℕ) (C : ℕ → ℕ) : Option (List (ℕ × ℕ)) :=
  if C 0 = 0 then none else decodeCounts (pairValencies k C)

theorem pairValencies_congr {k : ℕ} {C D : ℕ → ℕ} (h : ∀ b ≤ k, C b = D b) :
    pairValencies k C = pairValencies k D := by
  unfold pairValencies
  refine congrArg _ (List.map_congr_left ?_)
  intro i hi
  rw [h 0 (Nat.zero_le _),h (i+1) (List.mem_range.mp hi)]

theorem decodePairs_congr {k : ℕ} {C D : ℕ → ℕ} (h : ∀ b ≤ k, C b = D b) :
    decodePairs k C = decodePairs k D := by
  rw [decodePairs,decodePairs,h 0 (Nat.zero_le _),pairValencies_congr h]

noncomputable section

variable {K ι : Type} [Field K] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The number of ordered pairs at distance `b`, counting distinct
geometric points and not scheme lengths or choices of frames. -/
def pairCount (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : ℕ :=
  Nat.card {z : ↥(solutions (geometricCell K ι n) a m) ×
    ↥(solutions (geometricCell K ι n) a m) // k - (profile z.1 z.2).1 = b}

theorem pair_distance_zero (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    k - (profile P Q).1 = 0 ↔ P = Q := by
  change k - Module.finrank _ ↥(P.val ⊓ Q.val) = 0 ↔ _
  rw [Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact Subtype.ext ((Submodule.eq_of_le_of_finrank_le inf_le_left
      (P.property.1.trans_le h)).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_right (Q.property.1.trans_le h)))
  rintro rfl
  rw [inf_idem,P.property.1]

theorem pairCount_zero (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    pairCount K n m a 0 = genericDegree K n m a := by
  apply Nat.card_congr
  exact ⟨fun z => z.val.1,fun P => ⟨(P,P),(pair_distance_zero P P).mpr rfl⟩,
    fun z => Subtype.ext (Prod.ext rfl ((pair_distance_zero _ _).mp z.property)),
    fun _ => rfl⟩

theorem pairCount_above (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ)
    {b : ℕ} (h : k < b) : pairCount K n m a b = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun z => ?_⟩)
  exact (Nat.ne_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) h)) z.property

variable [CharZero K] [Fintype ι] (s : Shape a n m)
  (P : ↥(solutions (geometricCell K ι n) a m))

theorem pairCount_sum (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    (∑ b ∈ Finset.range (k+1), pairCount K n m a b) = genericDegree K n m a ^ 2 := by
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  let : Finite Ω := (geometric_cell_finite K s).1
  let d : Ω × Ω → Fin (k+1) :=
    fun z => ⟨k - (profile z.1 z.2).1,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ b : Fin (k+1), Nat.card {z : Ω × Ω // d z = b} := by
      refine Finset.sum_congr rfl fun b _ => Nat.card_congr ?_
      exact Equiv.subtypeEquivRight fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    _ = Nat.card (Ω × Ω) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv d)
    _ = _ := by rw [Nat.card_prod,pow_two]

include s in
/-- Transitivity and simultaneous invariance supply a product bijection
over the first projection. No canonical choice of a plane is needed. -/
theorem pairCount_eq_mul (b : ℕ) :
    pairCount K n m a b = genericDegree K n m a *
      Nat.card {Q : ↥(solutions (geometricCell K ι n) a m) // k - (profile P Q).1 = b} := by
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  choose σ hσ using fun X : Ω => global_transitive_all s ⟨P.val,P.property⟩ P X
  let f (X : Ω) := geometricAction K n m a (σ X)
  have inv (X Q : Ω) : profile X (f X Q) = profile P Q := by
    have h := Profile.invariant (σ X) P Q
    rw [hσ] at h
    exact h
  symm
  rw [show genericDegree K n m a = Nat.card Ω from rfl,← Nat.card_prod]
  refine Nat.card_congr ⟨fun z => ⟨(z.1,f z.1 z.2.val),?_⟩,
    fun z => (z.val.1,⟨(f z.val.1).symm z.val.2,?_⟩),?_,?_⟩
  · rw [inv]
    exact z.2.property
  · rw [← inv z.val.1,Equiv.apply_symm_apply]
    exact z.property
  · intro z
    exact Prod.ext rfl (Subtype.ext ((f z.1).symm_apply_apply _))
  · intro z
    exact Subtype.ext (Prod.ext rfl ((f z.val.1).apply_symm_apply _))

include s in
theorem pairCount_vanish (K : Type) [Field K] [CharZero K]
    (h : genericDegree K n m a = 0) (b : ℕ) : pairCount K n m a b = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun z => ?_⟩)
  exact (Nat.ne_of_gt (Nat.card_pos_iff.mpr
    ⟨⟨z.val.1⟩,(geometric_cell_finite K s).1⟩)) h

theorem pairCount_divides (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    genericDegree K n m a ∣ pairCount K n m a b := by
  by_cases h : genericDegree K n m a = 0
  · rw [pairCount_vanish s K h b]
    exact dvd_zero _
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  exact ⟨_,pairCount_eq_mul s P b⟩

include s in
theorem pairCount_quotient (b : ℕ) :
    pairCount K n m a b / pairCount K n m a 0 =
      Nat.card {Q : ↥(solutions (geometricCell K ι n) a m) // k - (profile P Q).1 = b} := by
  have h : 0 < genericDegree K n m a := Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩
  rw [pairCount_zero,pairCount_eq_mul s P b,Nat.mul_div_cancel_left _ h]

/-- The strictly increasing list of *distances* indexes the bins. We
never sort or deduplicate the *counts*. -/
private theorem distribution_of_bins {Ω : Type} [Finite Ω] (d : Ω → Ω → ℤ)
    (x : Ω) (diag : d x x = 0) (bound : ∀ y, 0 ≤ d x y ∧ d x y ≤ k)
    (v : ℕ → ℕ) (hv : ∀ b, v b = Nat.card {y // d x y = (b : ℤ)}) :
    distribution d x = ((List.range k).map fun i => v (i+1)).filter (· != 0) := by
  let bins := (List.range k).filter fun i => v (i+1) != 0
  have eq : distances d x = bins.map fun i => ((i+1 : ℕ) : ℤ) := by
    have sorted : (bins.map fun i => ((i+1 : ℕ) : ℤ)).SortedLT := by
      rw [List.sortedLT_iff_pairwise,List.pairwise_map]
      refine (List.pairwise_lt_range.filter _).imp ?_
      intro i j lt
      omega
    apply (distances_strict _ _).eq_of_mem_iff sorted
    intro a
    simp only [distances_mem,diag,List.mem_map,bins,List.mem_filter,List.mem_range,
      bne_iff_ne,hv,← Nat.pos_iff_ne_zero,Nat.card_pos_iff]
    constructor
    · rintro ⟨ha,y,rfl⟩
      obtain ⟨_,_⟩ := bound y
      refine ⟨(d x y).toNat - 1,⟨by omega,⟨⟨⟨y,by omega⟩⟩,inferInstance⟩⟩,by omega⟩
    rintro ⟨i,⟨_,⟨⟨⟨y,h⟩⟩,_⟩⟩,rfl⟩
    exact ⟨by omega,y,h⟩
  rw [distribution,eq,List.map_map,List.filter_map]
  exact List.map_congr_left fun i _ => (hv (i+1)).symm

theorem pairValencies_eq_flagCounts :
    pairValencies k (pairCount K n m a) = flagCounts s P := by
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  let : Finite Ω := (geometric_cell_finite K s).1
  let d : Ω → Ω → ℤ := fun H Q => (k : ℤ) - (profile H Q).1
  have eq (Q : Ω) : d P Q = ((k - (profile P Q).1 : ℕ) : ℤ) := by
    have h : (profile P Q).1 ≤ k := (Submodule.finrank_mono
      (show P.val ⊓ Q.val ≤ P.val from inf_le_left)).trans_eq P.property.1
    exact (Nat.cast_sub h).symm
  symm
  refine distribution_of_bins d P ?_ ?_ (fun b => pairCount K n m a b / pairCount K n m a 0) ?_
  · rw [eq,(pair_distance_zero _ _).mpr rfl,Nat.cast_zero]
  · intro Q
    rw [eq]
    omega
  · intro b
    rw [pairCount_quotient s P b]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun Q => ?_)
    rw [eq,Nat.cast_inj]

theorem decodePairs_flags (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) :
    decodePairs k (pairCount K n m a) = some xs ↔ Tower (geometricAction K n m a) xs := by
  rw [decodePairs,pairCount_zero]
  split
  · rename_i h
    refine ⟨(fun e => nomatch e),fun g => ?_⟩
    have bad : 0 = (towerCounts xs).sum + 1 := h.symm.trans g.card_of_counts
    omega
  rename_i h
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  rw [pairValencies_eq_flagCounts s P,arithmetic_decode_flags]

theorem decodePairs_incidence (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) :
    decodePairs k (pairCount K n m a) = some xs ↔ Tower (incidenceAction K n m a) xs := by
  rw [decodePairs_flags K s,incidence_tower_iff K s]

theorem decodePairs_eq_some_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) :
    decodePairs k (pairCount K n m a) = some xs ↔
      Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs := by
  rw [decodePairs_flags K s,incidence_tower_iff K s,and_self]

theorem decodePairs_eq_none_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    decodePairs k (pairCount K n m a) = none ↔ genericDegree K n m a = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨xs,g,_⟩ := arithmetic_of_shape s (Nat.pos_of_ne_zero hn)
    rw [(decodePairs_flags K s xs).mpr g] at h
    contradiction
  intro h
  rw [decodePairs,pairCount_zero,ite_eq_left h]

theorem decodePairs_eq_nil_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    decodePairs k (pairCount K n m a) = some [] ↔ genericDegree K n m a = 1 := by
  rw [decodePairs_flags K s]
  constructor
  · intro g
    exact g.degree
  intro h
  obtain ⟨hs,⟨Q⟩⟩ := Nat.card_eq_one_iff_unique.mp h
  exact .point ⟨Q,fun X => hs.elim X Q⟩

end

end ThreePlane.Exchange.Wreath
