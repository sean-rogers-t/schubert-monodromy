module

public import ThreeGlobal.ExchangeOppositePair
public import Schubert.PenSimpleGeneric

/-!
# Transversality to a fresh generic flag

A space constructed from the other labels is stable under derivations
that fix those labels. Given a nonzero common vector with the fresh
flag, differentiate it while moving one lower-triangular entry column.
This puts each missing basis direction in the sum of the two spaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place

abbrev Space (K ι : Type) [Field K] (n : ℕ) :=
  Submodule (Generic K ι n) (Fin n → Generic K ι n)

variable {K ι : Type} [Field K] {n : ℕ} {t i : ι}

/-- Only the entries at `t` may move. -/
def Fresh (D : Derivation K (Generic K ι n) (Generic K ι n)) (t : ι) : Prop :=
  ∀ i, i ≠ t → ∀ j r, D (geometricCell K ι n i j r) = 0

def Stable (t : ι) (W : Space K ι n) : Prop :=
  ∀ D : Derivation K (Generic K ι n) (Generic K ι n), Fresh D t →
    ∀ x ∈ W, (connection (Fin n) D).vec x ∈ W

theorem stable_flag (K : Type) [Field K] (ne : i ≠ t) (u : ℕ) :
    Stable t (flag (geometricCell K ι n i) u) := by
  intro D h x hx
  let b := geometricCell K ι n i
  have zero : logVelocity K b D = 0 := by
    apply b.ext
    intro j
    funext r
    rw [logVelocity_apply]
    exact h i ne j r
  have g := moves b D {j | j.val < u} x hx
  rw [zero, LinearMap.zero_apply, sub_zero] at g
  exact g

theorem stable_bot : Stable t (⊥ : Space K ι n) := by
  intro D _ x hx
  rw [Submodule.mem_bot] at hx
  rw [hx,map_zero]
  exact Submodule.zero_mem _

theorem Stable.inf {U V : Space K ι n} (h : Stable t U) (g : Stable t V) :
    Stable t (U ⊓ V) :=
  fun D d x hx => ⟨h D d x hx.1,g D d x hx.2⟩

theorem stable_iSup {J : Type} {W : J → Space K ι n} (h : ∀ i, Stable t (W i)) :
    Stable t (⨆ i, W i) := by
  intro D d x hx
  refine Submodule.iSup_induction W
    (motive := fun z => (connection (Fin n) D).vec z ∈ ⨆ i, W i)
    hx (fun i y hy => (le_iSup W i) (h i D d y hy))
    ?_ (fun u v hu hv => ?_)
  · rw [map_zero]; exact Submodule.zero_mem _
  rw [map_add]
  exact Submodule.add_mem _ hu hv

variable [Fintype ι] [CharZero K]

private theorem move_column (K : Type) [Field K] [CharZero K]
    (t : ι) {u q : Fin n} (lt : u < q) :
    ∃ D : Derivation K (Generic K ι n) (Generic K ι n), Fresh D t ∧
      ∀ j, logVelocity K (geometricCell K ι n t) D (geometricCell K ι n t j) =
        if j = u then geometricCell K ι n t q else 0 := by
  classical
  obtain ⟨x,hx,g,_⟩ := generic_entries K ι n
  let f : ↥(strictIndices ι n) → Generic K ι n := fun z =>
    if z.val.1 = t ∧ z.val.2.1 = u then geometricCell K ι n t q z.val.2.2 else 0
  obtain ⟨D,d⟩ := Schubert.PenSimple.prescribe hx f
  have col (i : ι) (j r : Fin n) :
      D (geometricCell K ι n i j r) =
        if i = t ∧ j = u then geometricCell K ι n t q r else 0 := by
    by_cases h : j < r
    · have e : geometricCell K ι n i j r = x ⟨(i,j,r),h⟩ := by
        simp [g,cellFrame,basisOfColumns_coe,lower,cellOver,h]
      rw [e]
      exact d ⟨(i,j,r),h⟩
    have eq : geometricCell K ι n i j r = if j = r then 1 else 0 := by
      simp [g,cellFrame,basisOfColumns_coe,lower,h]
    rw [eq]
    have z : D (if j = r then 1 else 0) = 0 := by split <;> simp
    rw [z]
    split
    next e =>
      have rq : r < q := by omega
      simp [g,cellFrame,basisOfColumns_coe,lower,not_lt_of_ge rq.le,rq.ne']
    rfl
  refine ⟨D, fun i hi j r => by rw [col, ite_eq_right (by tauto)], ?_⟩
  intro j
  funext r
  simp only [logVelocity_apply, col, true_and, ite_apply, Pi.zero_apply]

theorem Stable.transverse {W : Space K ι n} (h : Stable t W) {u : ℕ}
    (meet : ¬ Disjoint W (flag (geometricCell K ι n t) u)) :
    W ⊔ flag (geometricCell K ι n t) u = ⊤ := by
  let b := geometricCell K ι n t
  let C := flag b u
  rw [Submodule.disjoint_def] at meet
  push Not at meet
  obtain ⟨x,hx,hc,ne⟩ := meet
  have nz : b.repr x ≠ 0 := by simpa using ne
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr nz
  have ju : j.val < u := b.repr_support_subset_of_mem_span {s | s.val < u} hc hj
  have c := Finsupp.mem_support_iff.mp hj
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  by_cases qu : q.val < u
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨q,qu,rfl⟩)
  obtain ⟨D,fresh,col⟩ := move_column K t (show j < q by omega)
  have e : logVelocity K b D x = b.repr x j • b q := by
    calc
      _ = logVelocity K b D (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        simp only [map_smul, b, col, smul_ite, smul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
  apply ((W ⊔ C).smul_mem_iff c).mp
  rw [← e]
  have hv : (connection (Fin n) D).vec x ∈ W ⊔ C :=
    Submodule.mem_sup_left (h D fresh x hx)
  have hm : (connection (Fin n) D).vec x - logVelocity K b D x ∈ W ⊔ C :=
    Submodule.mem_sup_right (moves b D {s | s.val < u} x hc)
  simpa only [sub_sub_cancel] using (W ⊔ C).sub_mem hv hm

theorem Stable.meeting_bound {W : Space K ι n} (h : Stable t W) {u : ℕ}
    {x : Fin n → Generic K ι n} (hx : x ∈ W) (hc : x ∈ flag (geometricCell K ι n t) u)
    (ne : x ≠ 0) : n < finrank (Generic K ι n) W + u := by
  have meet : ¬ Disjoint W (flag (geometricCell K ι n t) u) :=
    fun dis => ne (Submodule.disjoint_def.mp dis _ hx hc)
  have r := Submodule.finrank_sup_add_finrank_inf_eq W (flag (geometricCell K ι n t) u)
  rw [h.transverse meet, finrank_top, finrank_pi, Fintype.card_fin, flag_dim] at r
  rw [disjoint_iff, ← Submodule.finrank_eq_zero] at meet
  omega

end ThreePlane.Compute.Opposite
