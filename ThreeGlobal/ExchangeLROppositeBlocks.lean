module

public import ThreeGlobal.ExchangeLROppositeComponents

/-!
# Opposite-flag blocks and the horizontal strip condition

For each row, intersect its prescribed step with the complementary
step of the second flag. The block has dimension one plus the unused
width. The blocks form a direct sum exactly when no consecutive rows of
the skew diagram share a column.
-/

@[expose] public section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Place ThreePlane.Duality

variable {K ι : Type} [Field K] {n m k : ℕ} {a : ι → Fin k → ℕ} {i j t : ι}

/-- The complement of `q` contains `p`, and the difference is a horizontal strip. -/
abbrev Horizontal (m : ℕ) (p q : Fin k → ℕ) : Prop :=
  (∀ r, p r + q r.rev ≤ m) ∧ ∀ r s, r < s → m ≤ p r + q s.rev

noncomputable def block (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (i j : ι) (r : Fin k) :
    Space K ι n :=
  steps (geometricCell K ι n) a m i r ⊓ steps (geometricCell K ι n) a m j r.rev

theorem stable_block (K : Type) [Field K] (hit : i ≠ t) (hjt : j ≠ t)
    (r : Fin k) : Stable t (block K n m a i j r) :=
  (stable_flag K hit _).inf (stable_flag K hjt _)

theorem block_rank [Fintype ι] (K : Type) [Field K] (s : Shape a n m) (hij : i ≠ j)
    (fit : ∀ r, a i r + a j r.rev ≤ m) (r : Fin k) :
    finrank (Generic K ι n) (block K n m a i j r) + (a i r + a j r.rev) = m+1 := by
  let g := geometricCell K ι n
  have full : steps g a m i r ⊔ steps g a m j r.rev = ⊤ := by
    apply top_unique
    rw [← generic_sup (n := n) K hij (prescribedPivots m (a i) r)]
    refine sup_le_sup le_rfl (flag_mono _ ?_)
    have := fit r
    have := s.size
    unfold prescribedPivots
    rw [Fin.val_rev]
    omega
  have h := Submodule.finrank_sup_add_finrank_inf_eq (steps g a m i r) (steps g a m j r.rev)
  rw [full, finrank_top, finrank_pi, Fintype.card_fin, steps_dim _ _ s.size,
    steps_dim _ _ s.size] at h
  change n + finrank (Generic K ι n) (block K n m a i j r) = _ at h
  unfold prescribedPivots at h
  rw [Fin.val_rev] at h
  have := s.bound i r
  have := s.bound j r.rev
  have := s.size
  omega

theorem direct_blocks [Fintype ι] (K : Type) [Field K] (s : Shape a n m)
    (hij : i ≠ j) (gap : ∀ r u, r < u → m ≤ a i r + a j u.rev) :
    Function.Injective (assemble (block K n m a i j)) := by
  classical
  let g := geometricCell K ι n
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  let S := Finset.univ.filter fun r => (z r).val ≠ 0
  by_contra bad
  have live : S.Nonempty := by
    by_contra off
    apply bad
    funext r
    apply Subtype.ext
    exact by_contra fun h => off ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let r := S.min' live
  have nz := (Finset.mem_filter.mp (S.min'_mem live)).2
  let u := prescribedPivots m (a i) r
  have upper : u ≤ n := by
    have := s.size
    dsimp [u,prescribedPivots]
    omega
  have rest : (∑ v ∈ Finset.univ.erase r, (z v).val) ∈ flag (g j) (n-u) := by
    apply Submodule.sum_mem
    intro v hv
    by_cases e : (z v).val = 0
    · rw [e]; exact Submodule.zero_mem _
    have lo : r ≤ v := S.min'_le v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    have hlt : r < v := lt_of_le_of_ne lo (Finset.mem_erase.mp hv).1.symm
    have le : prescribedPivots m (a j) v.rev ≤ n-u := by
      have := gap _ _ hlt
      have := s.size
      dsimp [u,prescribedPivots]
      omega
    exact flag_mono _ le (z v).property.2
  have eq : (∑ v ∈ Finset.univ.erase r, (z v).val) = -(z r).val :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans hz)
  rw [eq, Submodule.neg_mem_iff] at rest
  exact nz (Submodule.disjoint_def.mp
    (generic_disjoint K hij (show u + (n-u) ≤ n by omega)) _ (z r).property.1 rest)

theorem gap_of_direct [Fintype ι] (s : Shape a n m)
    (inj : Function.Injective (assemble (block K n m a i j))) :
    ∀ r v, r < v → m ≤ a i r + a j v.rev := by
  intro r v lt
  let g := geometricCell K ι n
  let w : Fin k := ⟨r.val+1,by omega⟩
  have rw' : r < w := Nat.lt_succ_self _
  have wv : w ≤ v := lt
  have fi := steps_mono g a s.rows s.bound i rw'.le
  have gj := steps_mono g a s.rows s.bound j (Fin.rev_lt_rev.mpr rw').le
  have d : Disjoint (steps g a m i r) (steps g a m j w.rev) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact Submodule.disjoint_def.mp (assemble_disjoint inj rw'.ne) x
      ⟨hx,gj hy⟩ ⟨fi hx,hy⟩
  have b := Submodule.finrank_sup_add_finrank_inf_eq (steps g a m i r) (steps g a m j w.rev)
  have h := Submodule.finrank_le (steps g a m i r ⊔ steps g a m j w.rev)
  rw [disjoint_iff.mp d, finrank_bot, steps_dim _ _ s.size, steps_dim _ _ s.size] at b
  rw [finrank_pi, Fintype.card_fin] at h
  have ord := s.rows j (Fin.rev_le_rev.mpr wv)
  have := s.size
  unfold prescribedPivots at b
  rw [Fin.val_rev] at b
  rw [show w.val = r.val+1 from rfl] at b
  omega

end ThreePlane.Compute.Opposite
