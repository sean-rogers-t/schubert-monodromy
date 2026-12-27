module

public import ThreeGlobal.ProfileSupportTest
public import ThreeGlobal.ProfilePosition

/-!
# Coordinate subspaces for the polynomial profile test

The feasibility inequalities are precisely what is needed for the two
prescribed supports to have the desired sizes and overlap. Arrow
preservation for these coordinate planes is an entrywise condition.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix Module ThreePlane.Pair ThreePlane.Bridge

variable {L ι : Type} [Field L] {m n r k : ℕ}

/-- The vectors vanishing outside the indicated coordinates. -/
def coordinatePlane (L : Type) [Field L] (n : ℕ) (p : ℕ → Prop) :
    Submodule L (Fin n → L) where
  carrier := {x | ∀ i, ¬ p i.val → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply, hx i hi, smul_zero]

private theorem good_coordinate (L : Type) [Field L] {p : ℕ → Prop}
    (t : Fin r → Fin n) (ht : Function.Injective t)
    (hp : ∀ i : Fin n, p i.val ↔ ∃ j, t j = i) : Good r (coordinatePlane L n p) := by
  let X := pivotInclusion L t
  have hb : Xᵀ * X = 1 := by
    ext i j
    have h := congrFun (Xᵀ.mulVec_single_one (t j)) i
    change (Xᵀ * X) i j = X (t j) i at h
    rw [h, Matrix.one_apply]
    simp [X, pivotInclusion, Pi.single_apply, ht.eq_iff, eq_comm]
  have hin (u : Fin r → L) (i : Fin n) (hi : ¬ p i.val) : (X *ᵥ u) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    have hj : i ≠ t j := fun h => hi ((hp i).mpr ⟨j,h.symm⟩)
    simp [X, pivotInclusion, Pi.single_apply, hj]
  refine ⟨X,Xᵀ,hb,le_antisymm ?_ ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact hin u
  intro x hx
  refine ⟨x ∘ t, ?_⟩
  funext i
  by_cases hi : p i.val
  · obtain ⟨j,rfl⟩ := (hp i).mp hi
    have h := congrFun (Matrix.mulVec_mulVec (x ∘ t) Xᵀ X) j
    rw [hb, Matrix.one_mulVec] at h
    change Pi.single (t j) (1 : L) ⬝ᵥ (X *ᵥ (x ∘ t)) = _ at h
    rw [single_dotProduct, one_mul] at h
    exact h
  · exact (hin _ i hi).trans (hx i hi).symm

private theorem good_left (L : Type) [Field L] (hr : r ≤ n) :
    Good r (coordinatePlane L n (leftIndex r)) := by
  apply good_coordinate L (Fin.castLE hr) (Fin.castLE_injective hr)
  intro i
  exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩, by rintro ⟨j,rfl⟩; exact j.isLt⟩

private theorem good_right (L : Type) [Field L] {d : ℕ} (hd : d ≤ r)
    (hr : r + (r - d) ≤ n) : Good r (coordinatePlane L n (rightIndex r d)) := by
  let t : Fin r → Fin n := fun j =>
    ⟨if j.val < d then j.val else r + (j.val - d), by split <;> omega⟩
  apply good_coordinate L t
  · intro i j hij
    have e := congrArg Fin.val hij
    dsimp [t] at e
    apply Fin.ext
    split_ifs at e <;> omega
  intro i
  constructor
  · rintro (hi | ⟨h₁,h₂⟩)
    · exact ⟨⟨i.val,by omega⟩, Fin.ext (ite_eq_left hi)⟩
    · refine ⟨⟨i.val - r + d,by omega⟩, Fin.ext ?_⟩
      dsimp [t]
      split <;> omega
  · rintro ⟨j,rfl⟩
    dsimp [t,rightIndex]
    split <;> omega

private theorem coordinate_inf {d : ℕ} (hd : d ≤ r) :
    coordinatePlane L n (leftIndex r) ⊓ coordinatePlane L n (rightIndex r d) =
      coordinatePlane L n (leftIndex d) := by
  ext x
  change (∀ i : Fin n, ¬ leftIndex r i.val → x i = 0) ∧
    (∀ i : Fin n, ¬ rightIndex r d i.val → x i = 0) ↔
    ∀ i : Fin n, ¬ leftIndex d i.val → x i = 0
  unfold leftIndex rightIndex
  constructor
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i.val < r
    · exact h₂ i (by omega)
    · exact h₁ i h
  · exact fun h => ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩

private theorem coordinate_carries {p q : ℕ → Prop} {M : Matrix (Fin m) (Fin n) L} :
    Carries M (coordinatePlane L n p) (coordinatePlane L m q) ↔
      ∀ i j, M i j ≠ 0 → p j.val → q i.val := by
  constructor
  · intro h i j hn hj
    by_contra hi
    have hx : (Pi.single j 1 : Fin n → L) ∈ coordinatePlane L n p := by
      intro u hu
      exact Pi.single_eq_of_ne (show u ≠ j from fun he => hu (he.symm ▸ hj)) _
    have hz := h _ hx i hi
    rw [Matrix.mulVec_single_one] at hz
    exact hn hz
  · intro h x hx i hi
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : M i j = 0
    · exact mul_eq_zero_of_left hz _
    · exact mul_eq_zero_of_right _ (hx j fun hj => hi (h i j hz hj))

variable (L : Type) [Field L] (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ)

/-- The fixed left coordinate plane at a vertex. -/
def supportLeft (v : ArmVertex ι n) : Submodule L (Fin (armDim v) → L) :=
  coordinatePlane L (armDim v) (leftIndex (armRank h k v))

/-- The fixed right coordinate plane at a vertex. -/
def supportRight (v : ArmVertex ι n) : Submodule L (Fin (armDim v) → L) :=
  coordinatePlane L (armDim v) (rightIndex (armRank h k v) (d v))

theorem support_ranks (f : Feasible h k d) (v : ArmVertex ι n) :
    Good (armRank h k v) (supportLeft L h k v) ∧
    Good (armRank h k v) (supportRight L h k d v) ∧
    finrank L ↥(supportLeft L h k v ⊓ supportRight L h k d v) = d v := by
  obtain ⟨hd,hr⟩ := f v
  refine ⟨good_left L (by omega), good_right L hd hr, ?_⟩
  rw [supportLeft, supportRight, coordinate_inf hd]
  exact finrank_of_good (good_left L (by omega))

variable {L h k d}

theorem allowed_iff_carries (b : ArmArrow ι n)
    (M : Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) L) :
    (∀ i j, M i j ≠ 0 → Allowed h k d ⟨b,i,j⟩) ↔
      Carries M (supportLeft L h k (armSource b)) (supportLeft L h k (armTarget b)) ∧
      Carries M (supportRight L h k d (armSource b)) (supportRight L h k d (armTarget b)) := by
  unfold supportLeft supportRight
  rw [coordinate_carries, coordinate_carries]
  exact ⟨fun u => ⟨fun i j hij => (u i j hij).1, fun i j hij => (u i j hij).2⟩,
    fun ⟨a,c⟩ i j hij => ⟨a i j hij,c i j hij⟩⟩

theorem feasible_of_code (z : ChainPair h k L) : Feasible h k (code z) := by
  intro v
  have hl := finrank_of_good (z.good_leftAt v)
  have hr := finrank_of_good (z.good_rightAt v)
  have hi := Submodule.finrank_mono (inf_le_left : z.leftAt v ⊓ z.rightAt v ≤ z.leftAt v)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (z.leftAt v) (z.rightAt v)
  have hn := Submodule.finrank_le (z.leftAt v ⊔ z.rightAt v)
  rw [finrank_pi, Fintype.card_fin] at hn
  unfold code
  omega

end ThreePlane.Profile
