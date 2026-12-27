module

public import ThreeGlobal.ProfileSupportPlanes

/-!
# A disjoint second plane adapted to the arrows

Along each arm enlarge the sum of the prescribed left plane and the
incoming image to twice the prescribed rank. A complement of the left
plane inside this sum gives the next second plane. At the common vertex
the two planes fill the ambient space, so all terminal arrows work at once.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module Matrix ThreePlane.Pair

variable {L ι : Type} [Field L] {n k : ℕ}

private theorem good_of_rank {U : Submodule L (Fin n → L)} (h : finrank L U = k) :
    Good k U := by
  let e := (finBasisOfFinrankEq L U h).equivFun.symm
  let f := U.subtype.comp e.toLinearMap
  have hi : Function.Injective f := U.subtype_injective.comp e.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f.toMatrix', g.toMatrix', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  rw [LinearMap.mulVecLin_toMatrix']
  exact (LinearMap.range_comp_of_range_eq_top U.subtype e.range).trans U.range_subtype

private theorem enlarge (U : Submodule L (Fin n → L)) (lo : finrank L U ≤ k) (hi : k ≤ n) :
    ∃ V : Submodule L (Fin n → L), U ≤ V ∧ finrank L V = k := by
  induction k, lo using Nat.le_induction with
  | base => exact ⟨U, le_rfl, rfl⟩
  | succ k _ ih =>
    obtain ⟨V,le,hv⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := V.exists_of_finrank_lt (by rw [hv, finrank_pi, Fintype.card_fin]; omega)
    have hn : x ∉ V := by simpa using hx 1 one_ne_zero
    exact ⟨_, le.trans le_sup_left, (Submodule.finrank_sup_span_singleton hn).trans
      (congrArg (· + 1) hv)⟩

private abbrev Second (U : Submodule L (Fin n → L)) (r : ℕ) :=
  {P : Submodule L (Fin n → L) // Good r P ∧ Disjoint U P}

private theorem extend_second {U W : Submodule L (Fin n → L)} (hu : Good k U)
    (hw : finrank L W ≤ k) (cap : k + k ≤ n) :
    ∃ P : Second U k, W ≤ U ⊔ P.val := by
  have du := finrank_of_good hu
  have ds := Submodule.finrank_sup_add_finrank_inf_eq U W
  obtain ⟨V,le,hv⟩ := enlarge (U ⊔ W) (by omega) cap
  obtain ⟨P,hd,hp⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (le_sup_left.trans le : U ≤ V)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U P
  rw [hp, hv, hd.eq_bot, finrank_bot, du] at dim
  exact ⟨⟨P, good_of_rank (by omega), hd⟩, (le_sup_right.trans le).trans_eq hp.symm⟩

variable {h : ι → Fin (n + 1) → ℕ}

private theorem second_arm (z : ChainPair h k L) (feasible : Feasible h k (fun _ => 0))
    (monotone : ∀ b : ArmArrow ι n, armRank h k (armSource b) ≤ armRank h k (armTarget b))
    (i : ι) :
    ∃ P : ∀ j, Second ((z.left i).W j) (h i j), ∀ j : Fin n,
      Carries ((z.ar i).step j) (P j.castSucc).val ((z.left i).W j.succ ⊔ (P j.succ).val) := by
  let T := fun j => Second ((z.left i).W j) (h i j)
  have cap (j : Fin (n+1)) : h i j + h i j ≤ j.val := (feasible (some (i,j))).2
  obtain ⟨p₀,_⟩ := extend_second ((z.left i).good 0)
    (W := ⊥) (by rw [finrank_bot]; exact Nat.zero_le _) (cap 0)
  have step (j : Fin n) (p : T j.castSucc) :
      ∃ q : T j.succ, Carries ((z.ar i).step j) p.val ((z.left i).W j.succ ⊔ q.val) := by
    have hl := Submodule.finrank_map_le ((z.ar i).step j).mulVecLin p.val
    rw [finrank_of_good p.property.1] at hl
    have hm : h i j.castSucc ≤ h i j.succ := monotone (i, some j)
    obtain ⟨q,hq⟩ := extend_second ((z.left i).good j.succ) (hl.trans hm) (cap j.succ)
    exact ⟨q, fun x hx => hq ⟨x,hx,rfl⟩⟩
  choose next hnext using step
  refine ⟨Fin.induction (motive := T) p₀ next, fun j => ?_⟩
  rw [Fin.induction_succ]
  exact hnext j _

/-- Choose disjoint planes of the prescribed ranks so that every arrow carries
the second source plane into the sum of the two target planes. -/
theorem exists_second_chain (z : ChainPair h k L) (feasible : Feasible h k (fun _ => 0))
    (balanced : n = k + k)
    (monotone : ∀ b : ArmArrow ι n, armRank h k (armSource b) ≤ armRank h k (armTarget b)) :
    ∃ P : ∀ v : ArmVertex ι n, Submodule L (Fin (armDim v) → L),
      (∀ v, Good (armRank h k v) (P v)) ∧
      (∀ v, Disjoint (z.leftAt v) (P v)) ∧
      ∀ b, Carries (z.matrixAt b) (P (armSource b)) (z.leftAt (armTarget b) ⊔ P (armTarget b)) := by
  obtain ⟨C,hC⟩ := z.H.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hC
  rw [finrank_of_good z.goodH, finrank_pi, Fintype.card_fin] at dim
  have gc : Good k C := good_of_rank (by omega)
  choose Q hQ using second_arm z feasible monotone
  let P : ∀ v : ArmVertex ι n, Second (z.leftAt v) (armRank h k v)
    | none => ⟨C, gc, hC.disjoint⟩
    | some (i,j) => Q i j
  refine ⟨fun v => (P v).val, fun v => (P v).property.1, fun v => (P v).property.2, ?_⟩
  rintro ⟨i, _ | j⟩
  · change Carries (z.ar i).terminal _ (z.H ⊔ C)
    rw [hC.sup_eq_top]
    exact fun _ _ => Submodule.mem_top
  exact hQ i j

end ThreePlane.Profile
