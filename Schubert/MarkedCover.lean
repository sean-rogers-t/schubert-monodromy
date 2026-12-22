module

public import Schubert.FrameReindex
public import Schubert.PermuteGraph
public import Schubert.FiniteMarks
public import Schubert.IncidenceCoordinates

@[expose] public section

/-!
# Covering all marked solutions by finitely many frame fibers

Choose a row permutation for the solution plane, and independently
a column permutation in each frame for its specified mark. A mark is
normalized using one nonzero coefficient. No assertion about the
dimension of the intersection is needed.
-/

noncomputable section
namespace Schubert.Reindex
open Matrix FrameMap FrameInputs ChartInputs Global Module

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}
local notation "V" => (α → K) × (β → K)

theorem pick_col (y : Target K α β d) (i : ι) (u : K × (Fin (d i) → K))
    (h : frame y i u ≠ 0) :
    ∃ (q : Equiv.Perm (Option (Fin (d i)))) (v : Option (Fin (d i)) → K) (c : K),
      v (q none) = 1 ∧ c ≠ 0 ∧
      frame y i (v none, fun j => v (some j)) = c • frame y i u := by
  classical
  let f : Option (Fin (d i)) → K := fun j => j.elim u.1 u.2
  have ex : ∃ j, f j ≠ 0 := by
    by_contra! he
    apply h
    have hu : u = 0 := Prod.ext (he none) (funext fun j => he (some j))
    rw [hu,map_zero]
  obtain ⟨j,hj⟩ := ex
  refine ⟨Equiv.swap none j, fun l => (f j)⁻¹ * f l,(f j)⁻¹,?_,inv_ne_zero hj,?_⟩
  · rw [Equiv.swap_apply_left]
    exact inv_mul_cancel₀ hj
  · rw [← map_smul]
    rfl

variable [Fintype α] [Fintype β]

theorem normalize_line (y : Target K α β d) (p : Equiv.Perm (α ⊕ β))
    (H : Submodule K V) (i : ι) (L : Lines (H ⊓ LinearMap.range (frame y i))) :
    ∃ (q : Equiv.Perm (Option (Fin (d i)))) (l : Fin (d i) → K),
      ∀ Q : Cols d, Q i = q →
        let x := frame (rearrange y p Q) i (1,-l)
        x ∈ H.map (Reindex.rows K p).toLinearMap ∧
        L.val.map (Reindex.rows K p).toLinearMap = Submodule.span K {x} := by
  classical
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K L.val by rw [L.property.1]; decide)
  have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hmem : x.val ∈ H ⊓ LinearMap.range (frame y i) := L.property.2 x.property
  obtain ⟨u,hu⟩ := hmem.2
  obtain ⟨q,v,c,hq,hc,hv⟩ := pick_col y i u (by rw [hu]; exact hn)
  refine ⟨q,-(fun j => v (q (some j))), fun Q hQ => ?_⟩
  dsimp only
  have e := rearrange_combo y p Q i v
  rw [hQ,hq,hv,hu] at e
  rw [neg_neg,e]
  have hm := L.val.smul_mem c x.property
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one L.property.1 hm (smul_ne_zero hc hn)
  refine ⟨⟨_,H.smul_mem c hmem.1,rfl⟩,?_⟩
  refine (congrArg (Submodule.map (Reindex.rows K p).toLinearMap) hs).trans ?_
  rw [Submodule.map_span,Set.image_singleton]
  rfl


abbrev Family (y : Target K α β d) :=
  Marked (Fintype.card α) (fun i => LinearMap.range (frame y i))

/-- The same marked solution in the permuted frame. -/
def Presents (y : Target K α β d) (M : Family y)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols d) (z : Source K α β d) : Prop :=
  forget z = rearrange y p q ∧
  M.fst.val.map (Reindex.rows K p).toLinearMap =
    LinearMap.range (inc z.1.1.mulVecLin) ∧
  ∀ i, (M.snd i).val.map (Reindex.rows K p).toLinearMap =
    Submodule.span K {frame (rearrange y p q) i (1,-z.1.2 i)}

theorem presents (y : Target K α β d) (M : Family y) :
    ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols d) (z : Source K α β d), Presents y M p q z := by
  classical
  obtain ⟨p,X,hX⟩ := exists_graph M.fst.val M.fst.property.1
  choose q l h using fun i => normalize_line y p M.fst.val i (M.snd i)
  have hI : Incident X l (rearrange y p q) := by
    intro i
    have hm := (h i q rfl).1
    rw [hX] at hm
    obtain ⟨t,ht⟩ := hm
    change (frame (rearrange y p q) i (1,-l i)).2 =
      X *ᵥ (frame (rearrange y p q) i (1,-l i)).1
    rw [← ht]
    rfl
  let P : Incidence K α β d := ⟨((X,l),rearrange y p q),hI⟩
  exact ⟨p,q,incidenceEquiv.symm P,forget_incidenceEquiv_symm P,hX,fun i => (h i q rfl).2⟩

omit [Fintype β] in
theorem Presents.unique {y : Target K α β d} {M N : Family y}
    {p : Equiv.Perm (α ⊕ β)} {q : Cols d} {z : Source K α β d}
    (h : Presents y M p q z) (h' : Presents y N p q z) : M = N := by
  have inj := Submodule.map_injective_of_injective (Reindex.rows K p).injective
  obtain ⟨H,A⟩ := M
  obtain ⟨G,B⟩ := N
  have e : H = G := Subtype.ext (inj (h.2.1.trans h'.2.1.symm))
  subst G
  exact congrArg (Sigma.mk H) (funext fun i => Subtype.ext
    (inj ((h.2.2 i).trans (h'.2.2 i).symm)))

end Schubert.Reindex
