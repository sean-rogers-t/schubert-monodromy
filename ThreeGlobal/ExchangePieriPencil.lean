module

public import ThreeGlobal.ExchangePieriTwo

/-!
# Linear pencils through a forced point

Fix x in a cut of weight dᵢ. In the quotient by x every other
condition is linear, of codimension at most its weight. Consequently
if dᵢ ≥ w then x extends to a solution. If dᵢ > w there are distinct
extensions, contradicting the profile gap for generic flags.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality
open scoped Pointwise

variable {K E ι : Type} [Field K] [Field E] [Fintype ι] {m n : ℕ}
    {a : ι → Fin 2 → ℕ} {g : ι → Frame E (Fin n)} {x y : Fin n → E}

def join (x y : Fin n → E) : Space E n := E ∙ x ⊔ E ∙ y

theorem join_left (x y : Fin n → E) : x ∈ join x y :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

theorem join_right (x y : Fin n → E) : y ∈ join x y :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem span_le {B : Space E n} (h : x ∈ B) : E ∙ x ≤ B :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)

theorem join_le {B : Space E n} (hx : x ∈ B) (hy : y ∈ B) : join x y ≤ B :=
  sup_le (span_le hx) (span_le hy)

theorem join_dim (hx : x ≠ 0) (hy : y ∉ E ∙ x) : finrank E (join x y) = 2 := by
  have n : y ≠ 0 := fun e => hy (e.symm ▸ Submodule.zero_mem _)
  have dis : Disjoint (E ∙ x) (E ∙ y) :=
    Submodule.disjoint_span_singleton.mpr (fun t => (hy t).elim)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (E ∙ x) (E ∙ y)
  rwa [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx,finrank_span_singleton n] at h

theorem extension_space (s : Shape a n m) (g : ι → Frame E (Fin n)) {i : ι}
    (hx : x ∈ cut g a m i) (hne : x ≠ 0) :
    ∃ Y : Space E n, x ∈ Y ∧ weight a i + 2 ≤ finrank E Y + width m a ∧
      ∀ y ∈ Y, y ∉ E ∙ x → Solution g a m (join x y) := by
  classical
  let t := (Finset.univ.erase i).filter fun j => x ∉ cut g a m j
  let A := fun j => cut g a m j ⊔ E ∙ x
  let Y := common g a m ⊓ t.inf A
  have xi : x ∈ common g a m := hx.1
  have lx : E ∙ x ≤ common g a m := span_le xi
  have xY : x ∈ Y :=
    (show E ∙ x ≤ Y from le_inf lx (Finset.le_inf fun _ _ => le_sup_right))
      (Submodule.mem_span_singleton_self _)
  refine ⟨Y,xY,?_,fun y hy outside => ?_⟩
  · have e : finrank E (common g a m) ≤ finrank E Y + ∑ j ∈ t, weight a j := by
      apply common_bound
      intro j hj
      have xj := (Finset.mem_filter.mp hj).2
      have l : A j ≤ common g a m := sup_le (cut_le _ _ _ _) lx
      have dis : Disjoint (cut g a m j) (E ∙ x) :=
        Submodule.disjoint_span_singleton.mpr (fun w => (xj w).elim)
      have d := Submodule.finrank_sup_add_finrank_inf_eq (cut g a m j) (E ∙ x)
      rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hne] at d
      rw [inf_eq_right.mpr l]
      dsimp only [A]
      have := cut_dim s g j
      omega
    have b := Finset.sum_le_sum_of_subset (f := weight a)
      (show t ⊆ Finset.univ.erase i from Finset.filter_subset ..)
    have ar := (Finset.add_sum_erase Finset.univ (weight a) (Finset.mem_univ i)).trans (areas s).2
    have := common_dim s g
    omega
  refine solution_iff.mpr ⟨join_dim hne outside,join_le xi hy.1,fun j => ?_⟩
  by_cases xj : x ∈ cut g a m j
  · exact ⟨_,join_left _ _,xj,hne⟩
  have jt : j ∈ t := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨fun e => xj (e.symm ▸ hx), Finset.mem_univ _⟩,xj⟩
  have ay : y ∈ A j := (show t.inf A ≤ A j from Finset.inf_le jt) hy.2
  obtain ⟨z,hz,u,hu,e⟩ := Submodule.mem_sup.mp ay
  have zl : z ∈ join x y := by
    rw [eq_sub_iff_add_eq.mpr e]
    exact Submodule.sub_mem _ (join_right _ _) (Submodule.mem_sup_left hu)
  exact ⟨z,zl,hz,fun h => outside ((by simpa [h] using e : u = y) ▸ hu)⟩

theorem extends_point (s : Shape a n m) (g : ι → Frame E (Fin n)) {i : ι}
    (big : width m a ≤ weight a i) (hx : x ∈ cut g a m i) (hne : x ≠ 0) :
    ∃ P : ↥(solutions g a m), x ∈ P.val := by
  obtain ⟨Y,_,d,h⟩ := extension_space s g hx hne
  have b : ¬ Y ≤ E ∙ x := fun le => by
    have w := Submodule.finrank_mono le
    rw [finrank_span_singleton hne] at w
    omega
  obtain ⟨y,hy,ny⟩ := not_le_iff_exists_mem_notMem.mp b
  exact ⟨⟨_,h y hy ny⟩,join_left _ _⟩

variable [CharZero K]

theorem common_point (s : Shape a n m) {P Q : ↥(solutions (geometricCell K ι n) a m)}
    {x : Fin n → Generic K ι n} (hx : x ∈ P.val) (hy : x ∈ Q.val) (hne : x ≠ 0) : P = Q :=
  near_eq s P Q (Nat.succ_le_succ (meets_iff.mp ⟨x,hx,hy,hne⟩))

/-- The polygon inequality is necessary, even with empty or repeated labels. -/
theorem necessary (s : Shape a n m) (P : ↥(solutions (geometricCell K ι n) a m)) (i : ι) :
    weight a i ≤ width m a := by
  obtain ⟨x,hx,xi,hne⟩ := (solution_iff.mp P.property).2.2 i
  obtain ⟨Y,_,d,h⟩ := extension_space s _ xi hne
  have l : Y ≤ P.val := by
    intro y hy
    by_cases ny : y ∈ (Generic K ι n) ∙ x
    · exact span_le hx ny
    let Q : ↥(solutions (geometricCell K ι n) a m) := ⟨_,h y hy ny⟩
    have eq : Q = P := common_point s (join_left _ _) hx hne
    exact eq ▸ (show y ∈ Q.val from join_right _ _)
  have := (Submodule.finrank_mono l).trans P.property.1.le
  omega

theorem overfull (K : Type) [Field K] [CharZero K] (s : Shape a n m) {i : ι}
    (bad : width m a < weight a i) : genericDegree K n m a = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun P => (not_lt_of_ge (necessary s P i)) bad⟩)

end ThreePlane.Compute.Pieri
