module

public import ThreePlane.FullFlags
public import ThreePlane.Transverse
public import ThreePlane.Conormal

/-!
The conormal estimate with complete flag frames. One transverse witness
over a possibly different field suffices. The only genericity input is
a transcendence-degree lower bound on the flag entries.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L F ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Field F]
variable {n k m : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
variable {H : Submodule L (Fin n → L)}

/-- A witness for positivity. No map between the reference field F and the
generic-point field L is needed. -/
def Positive (F : Type*) [Field F] (a : ι → Fin k → ℕ) (n m : ℕ) : Prop :=
  ∃ (g' : ι → Frame F (Fin n)) (H' : Submodule F (Fin n → F)),
    Solution g' a m H' ∧ JointTransverse H' (steps g' a m)

variable [Fintype ι]

theorem positive_bound (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    (witness : Positive F a n m) {P : ι → Submodule L (Fin n → L)}
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = steps g a m i j)
    (hb : finrank L (Fin n → L) = ∑ i, finrank L ((Fin n → L) ⧸ P i)) :
    finrank L H ≤ ∑ i, finrank L (H.map (P i).mkQ) := by
  obtain ⟨g', H', h', ht⟩ := witness
  refine ht.transfer_le (by simp) (h'.1.trans h.1.symm) ?_ ?_ sel hb.le
  · intro i j
    rw [steps_dim _ _ p.size, steps_dim _ _ p.size]
  intro i j
  rw [exact_ranks p d h i j]
  exact h'.2 i j

variable {ω : Dual L (ι → End L (Fin n → L))} {A : ι → End L (Fin n → L)}

/-- The generic conormal dimension lemma. In all ranks, a flag tuple of
transcendence defect at most one cannot support a normal with image a line.
No finiteness of the fiber, or assumption on its multiplicities, is used. -/
theorem generic_conormal_dimension (p : Shape a n m) (witness : Positive F a n m)
    (d : Divisorial K g) (h : Solution g a m H) (hn : Normal H (steps g a m) ω)
    (rep : Represents ω A) : 2 ≤ finrank L (shared A) := by
  by_contra hsmall
  obtain ⟨e, hem, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (rep.shared_ne_bot hn.1)
  have hl : Submodule.span L {e} = shared A := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hem))
    rw [finrank_span_singleton he]
    omega
  obtain ⟨P, φ, sel, data, hω⟩ :=
    rep.choose_steps hn (steps_mono g a p.rows p.bound) he (rep.shared_le hn hem) hl.ge
  have t := (motions p d h).targetJets hn sel data hω
  have s := (motions p d h).sourceJets sel data
  have hb := positive_bound p d h witness sel (t.balance data)
  obtain ⟨u, hu, hbad⟩ := missing_residues hb data.nz data.inH data.inP
  exact hbad (lift_inside data t s u hu)

/-- One common target tensor tuple, simultaneously for all critical
solutions. Existence is asserted as soon as there is a critical solution. -/
theorem generic_shared (p : Shape a n m) (witness : Positive F a n m)
    (d : Divisorial K g) (h : Solution g a m H) (c : Critical H (steps g a m)) :
    ∃ (ω : Dual L (ι → End L (Fin n → L))) (A : ι → End L (Fin n → L)),
      Represents ω A ∧ 2 ≤ finrank L (shared A) ∧
      ∀ P, Solution g a m P → Critical P (steps g a m) →
        Normal P (steps g a m) ω ∧ shared A ≤ P := by
  obtain ⟨ω, hn⟩ := c.normal (expected p d h)
  obtain ⟨A, ha, _⟩ := existsUnique_trace_tuple ω
  have r : Represents ω A := ha
  refine ⟨ω, A, r, generic_conormal_dimension p witness d h hn r, ?_⟩
  intro P hp cp
  have hP := common_normal p d h hn hp cp
  exact ⟨hP, r.shared_le hP⟩

end ThreePlane.Frame
