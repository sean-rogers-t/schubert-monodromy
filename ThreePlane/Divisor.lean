module

public import ThreePlane.NoRankOne
public import ThreePlane.ExactWitness
public import ThreePlane.LocalFiber

/-!
At a tuple of independent frames of transcendence defect at most one:
* all nonzero fixed-input tangent maps have rank at least two,
* the shared conormal image has dimension at least two,
* in ranks at most three there is at most one critical plane and its
  actual localized coordinate ring is the dual numbers.

The rank assumptions enter both sides of the last assertion. No finiteness
or reducedness of the solution set is assumed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H P E : Submodule L (Fin n → L)} {X Z : End L (Fin n → L)}
variable [Fintype ι]

lemma row_dimension (p : Shape a n m) (h : Solution g a m H)
    (hr : ∀ i j, finrank L ↥(H ⊓ steps g a m i j) = j.val + 1) (i j) :
    finrank L (H ⊔ steps g a m i j : Submodule L (Fin n → L)).dualAnnihilator = a i j :=
  finrank_flag_dual_row (G := flag (g i)) (p.bound i) (by simp [p.size]) h.1
    (fun t => (flag_dim _ t).trans (by rw [p.size])) (hr i) j

/-- All-rank exclusion of rank-one vertical tangent maps. -/
theorem tangent_rank (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (h : Solution g a m H) (hx : CriticalAt H (steps g a m) X) :
    2 ≤ finrank L (action H X).range := by
  obtain ⟨g', H', h', hr, h0⟩ := w.exact p
  apply hx.rank_ge_two (motions p d h) (expected p d h) h0
    (steps_mono g' a p.rows p.bound) (h.1.trans h'.1.symm)
  · have he := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have he' := Subspace.finrank_add_finrank_dualAnnihilator_eq H'
    rw [h.1] at he
    rw [h'.1] at he'
    simp only [finrank_pi, Fintype.card_fin] at he he'
    omega
  · intro i j
    exact (exact_ranks p d h i j).trans (hr i j).symm
  · intro i j
    exact (row_dimension p h (exact_ranks p d h) i j).trans (row_dimension p h' hr i j).symm

/-- Rank plus the dimension fixed in H cannot exceed k. -/
lemma rank_plus_fixed (X : End L (Fin n → L)) (he : E ≤ H) (ht : E.map X ≤ H) :
    finrank L (action H X).range + finrank L E ≤ finrank L H := by
  have hker : E.comap H.subtype ≤ LinearMap.ker (action H X) := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero H).mpr (ht (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hl := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe he).finrank_eq] at hl
  have h := (action H X).finrank_range_add_finrank_ker
  omega

/-- Two distinct solutions through a common hyperplane produce a rank-one
tangent at the first. A separating functional supplies its matrix. -/
theorem through_unique (p : Shape a n m) (w : Positive F a n m)
    (d : Divisorial K g) (h : Solution g a m H) (hp : Solution g a m P)
    (he : E ≤ H) (hep : E ≤ P) (hl : k ≤ finrank L E + 1) : P = H := by
  by_contra hne
  have hph : ¬ P ≤ H := fun hs =>
    hne (Submodule.eq_of_le_of_finrank_le hs (h.1.trans hp.1.symm).le)
  have hhe : ¬ H ≤ E := fun hs =>
    hne (Submodule.eq_of_le_of_finrank_le (hs.trans hep) (hp.1.trans h.1.symm).le).symm
  obtain ⟨v, hv, hn⟩ := Set.not_subset.mp hph
  obtain ⟨x, hx, hxe⟩ := Set.not_subset.mp hhe
  obtain ⟨α, ha, hzero⟩ := separator hxe
  let T := α.smulRight v
  have ht : E.map T ≤ H := by
    rintro _ ⟨u,hu,rfl⟩
    simp [T,hzero u hu]
  have hcrit : CriticalAt H (steps g a m) T := by
    constructor
    · intro i j y hy
      change (T - 0) y ∈ H ⊔ steps g a m i j
      rw [sub_zero]
      by_cases hyE : y ∈ E
      · simp [T, hzero y hyE]
      have hlt : E ⊓ steps g a m i j < H ⊓ steps g a m i j :=
        lt_of_le_not_ge (inf_le_inf_right _ he) (fun hs => hyE (hs hy).1)
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      rw [exact_ranks p d h i j] at hdim
      have hvp : P ⊔ steps g a m i j = E ⊔ steps g a m i j :=
        (fixed_active_step (in_through.mpr ⟨hep,hp⟩) hl (i,j) hdim).1
      have hvS : v ∈ H ⊔ steps g a m i j :=
        (sup_le_sup_right he _) ((le_sup_left.trans hvp.le : P ≤ E ⊔ steps g a m i j) hv)
      exact (H ⊔ steps g a m i j).smul_mem _ hvS
    · intro hz
      have heq := action_eq_zero.mp hz x hx
      exact hn (by simpa [T,ha] using heq)
  have h₁ := rank_plus_fixed T he ht
  have h₂ := tangent_rank p w d h hcrit
  have h₃ := h.1
  omega


/-- Necessary condition for a nontrivial second-order lift in any rank.
Both summands on the left are at least two separately. -/
theorem contact_bound (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (h : Solution g a m H) (hx : CriticalAt H (steps g a m) X)
    {ω : Dual L (ι → End L (Fin n → L))} {A : ι → End L (Fin n → L)}
    (hn : Normal H (steps g a m) ω) (aω : Represents ω A)
    (hz : ∀ i j, SecondLift H (steps g a m i j) X Z) :
    (2 ≤ finrank L (action H X).range) ∧ 2 ≤ finrank L (shared A) ∧
      finrank L (action H X).range + finrank L (shared A) ≤ k :=
  ⟨tangent_rank p w d h hx, generic_conormal_dimension p w d h hn aω,
   (rank_plus_fixed X (aω.shared_le hn)
     (hx.preserve_shared (motions p d h) (expected p d h) hz hn aω)).trans h.1.le⟩

theorem unique_critical (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m))
    (hp : Solution g a m P) (cp : Critical P (steps g a m)) : P = H := by
  obtain ⟨_,_,_,hdim,hall⟩ := generic_shared p w d h c
  exact through_unique p w d h hp (hall H h c).2 (hall P hp cp).2 (by omega)

theorem no_second_lift (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (h : Solution g a m H) (hx : CriticalAt H (steps g a m) X) :
    ¬∀ i j, SecondLift H (steps g a m i j) X Z := by
  intro hz
  obtain ⟨ω, hn⟩ := Critical.normal ⟨X,hx⟩ (expected p d h)
  obtain ⟨A, ha, _⟩ := existsUnique_trace_tuple ω
  have hb := contact_bound p w d h hx hn (A := A) ha hz
  omega

open LocalLength

theorem no_second {R : Type*} [CommRing R] [Algebra L R]
    {π : R →ₐ[L] L} {B : PlaneChart π H}
    (b : Equations g a m B) (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (h : Solution g a m H) {f : Dual L R} (hd : First π f) (hne : f ≠ 0) :
    ¬∃ u : Dual L R, Second π f u := by
  rintro ⟨u, hu⟩
  obtain ⟨T, ht⟩ := B.realizes f
  obtain ⟨Z, hz⟩ := B.realizes u
  apply no_second_lift (Z := Z) p w d hk h (b.critical p d h ht hd hne)
  intro i j
  have he : B.RankLE (steps g a m i j) (finrank L H - (j.val+1)) := by
    rw [h.1]
    exact b i j
  exact he.second (exact_ranks p d h i j) ht hz hd hu

/-- Each critical point in rank at most three is an actual double
point of the affine fiber scheme. -/
theorem local_double (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) := by
  obtain ⟨f, ht, hn⟩ := h.critical_tangent c
  exact ⟨localizedDualNumber _ (augIdeal_fg h.point) ht hn
    (fun _ hu => h.equations.scalar p d h ht hn hu)
    (no_second h.equations p w d hk h ht hn)⟩

/-- Generic branch-fiber theorem in the Schubert graph charts. Assuming
some critical solution exists, exactly one is critical and double.
At every other solution the localized algebra is the ground field. -/
theorem divisor_fiber (p : Shape a n m) (w : Positive F a n m) (d : Divisorial K g)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
    ∀ P, ∀ hp : Solution g a m P, P ≠ H →
      ¬Critical P (steps g a m) ∧ Nonempty (hp.fiberRing ≃ₐ[L] L) := by
  refine ⟨local_double p w d hk h c, fun P hp hn => ?_⟩
  have hs : ¬Critical P (steps g a m) := fun cp => hn (unique_critical p w d hk h c hp cp)
  exact ⟨hs, hp.simple p d hs⟩

end ThreePlane.Frame
