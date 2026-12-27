module

public import ThreeGlobal.ProfileConstraint
public import ThreeGlobal.ProfilePosition
public import ThreeGlobal.ProfileEulerFacts

/-!
# The mixed Euler inequalities

Take pairs (H,P) and (H,R) on the same independent arrows. The mixed
test restricts the source to H ∩ P and projects at the target modulo
H + R. It is weaker than preserving H, so every arrow motion can still
be absorbed modulo these conditions. For a single pair one instead
imposes both sets of conditions. Counting the overlap gives the reverse
inequality on the diagonal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix Module ThreePlane.Pair ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n k m : ℕ} {h : ι → Fin (n+1) → ℕ}

abbrev Packet (ι : Type) (n : ℕ) (L : Type) [Field L] :=
  ∀ v : ArmVertex ι n, Submodule L (Fin (armDim v) → L)

def preserved (ar : ι → Arrows n L) (P : Packet ι n L) : Prop :=
  ∀ b : ArmArrow ι n, matrixOf ar b ∈ stable (P (armSource b)) (P (armTarget b))

theorem left_preserved (z : ChainPair h k L) : preserved z.ar z.leftAt := by
  intro b
  rw [matrixOf_pair]
  exact z.carries_leftAt b

theorem right_preserved (z : ChainPair h k L) : preserved z.ar z.rightAt := by
  intro b
  rw [matrixOf_pair]
  exact z.carries_rightAt b

theorem preserved.inf {ar : ι → Arrows n L} {U V : Packet ι n L}
    (u : preserved ar U) (v : preserved ar V) : preserved ar (U ⊓ V) :=
  fun b x hx => ⟨u b x hx.1, v b x hx.2⟩

theorem preserved.sup {ar : ι → Arrows n L} {U V : Packet ι n L}
    (u : preserved ar U) (v : preserved ar V) : preserved ar (U ⊔ V) := by
  intro b x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Matrix.mulVec_add]
  exact Submodule.mem_sup.mpr ⟨_,u b _ hy,_,v b _ hz,rfl⟩

theorem preserves_change {ar : ι → Arrows n L} {U V : Packet ι n L}
    (u : preserved ar U) (v : preserved ar V)
    (X : Changes ι n L) (hx : ∀ t, X t ∈ stable (U t) (V t)) (b : ArmArrow ι n) :
    deltaAt ar X b ∈ stable (U (armSource b)) (V (armTarget b)) := by
  intro x h
  rw [deltaAt, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact Submodule.sub_mem _ (hx _ _ (u b x h)) (v b _ (hx _ x h))

def pairConstraints (z : ChainPair h k L) : System ι n L :=
  fun u v => stable (z.leftAt u) (z.leftAt v) ⊓ stable (z.rightAt u) (z.rightAt v)

def exterior (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : VectorZ ι n) : VectorZ ι n :=
  dims ι n - ranks h k - ranks h k + d

theorem codim_sum (z : ChainPair h k L) (v : ArmVertex ι n) :
    (armDim v : ℤ) - finrank L ↥(z.leftAt v ⊔ z.rightAt v) =
      exterior h k (asInt (code z)) v := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (z.leftAt v) (z.rightAt v)
  rw [finrank_of_good (z.good_leftAt v), finrank_of_good (z.good_rightAt v)] at e
  simp only [exterior,dims,ranks,asInt,code,Pi.add_apply,Pi.sub_apply]
  omega

theorem pair_corank (z : ChainPair h k L) (u v : ArmVertex ι n) :
    coRank (pairConstraints z) u v =
      2 * (ranks h k u * ((dims ι n - ranks h k) v)) -
      asInt (code z) u * exterior h k (asInt (code z)) v := by
  rw [coRank,pairConstraints,stable_inf_rank,codim_sum,finrank_of_good (z.good_leftAt u),
    finrank_of_good (z.good_rightAt u),finrank_of_good (z.good_leftAt v),
    finrank_of_good (z.good_rightAt v)]
  simp only [asInt,code,ranks,dims,Pi.sub_apply]
  ring

variable [Fintype ι]

theorem excess_pair (z : ChainPair h k L) :
    excess (pairConstraints z) =
      2 * euler (ranks h k) (dims ι n - ranks h k) -
        euler (asInt (code z)) (exterior h k (asInt (code z))) := by
  simp only [excess,pair_corank,euler,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

variable [CharZero K]

/-- Both constraints at once. -/
theorem diagonal_bound {a : ι → Fin k → ℕ} (s : Shape a n m) (z : ChainPair (heights s) k L)
    (hi : AlgebraicIndependent K (entries z.ar)) :
    euler (asInt (code z)) (exterior (heights s) k (asInt (code z))) ≤ 0 := by
  have h : 0 ≤ excess (pairConstraints z) := by
    apply excess_nonneg _ z.ar _ (velocity z hi)
    intro X hx b
    exact ⟨preserves_change (left_preserved z) (left_preserved z) X (fun t => (hx t).1) b,
      preserves_change (right_preserved z) (right_preserved z) X (fun t => (hx t).2) b⟩
  rw [excess_pair,euler_shape] at h
  omega

/-- Compare the common part in one pair with the exterior of another. -/
theorem mixed_bound (z w : ChainPair h k L) (hi : AlgebraicIndependent K (entries z.ar))
    (har : z.ar = w.ar) (hl : ∀ v, z.leftAt v = w.leftAt v) :
    0 ≤ euler (asInt (code z)) (exterior h k (asInt (code w))) := by
  let C : System ι n L := fun u v =>
    stable (z.leftAt u ⊓ z.rightAt u) (w.leftAt v ⊔ w.rightAt v)
  have he (u v : ArmVertex ι n) : coRank C u v =
      asInt (code z) u * exterior h k (asInt (code w)) v := by
    unfold coRank C
    rw [stable_rank,codim_sum,sub_sub_cancel]
    rfl
  have hb : 0 ≤ excess C := by
    apply excess_nonneg C z.ar
    · have hw := (left_preserved w).sup (right_preserved w)
      rw [← har] at hw
      exact preserves_change ((left_preserved z).inf (right_preserved z)) hw
    intro N
    obtain ⟨X,hX⟩ := velocity z hi N
    refine ⟨X,fun b x hx => Submodule.mem_sup_left ?_⟩
    rw [← hl]
    exact (hX b).1 x hx.1
  simpa only [excess,he,euler] using hb

theorem gap_square (z w : VectorZ ι n) (h : ι → Fin (n+1) → ℕ) (k : ℕ)
    (hz : euler z (exterior h k z) ≤ 0) (hw : euler w (exterior h k w) ≤ 0)
    (hzw : 0 ≤ euler z (exterior h k w)) (hwz : 0 ≤ euler w (exterior h k z)) :
    euler (z - w) (z - w) ≤ 0 := by
  have e : euler (z-w) (z-w) = euler z (exterior h k z) + euler w (exterior h k w) -
      euler z (exterior h k w) - euler w (exterior h k z) := by
    simp only [euler,exterior,Pi.sub_apply,Pi.add_apply,sub_mul,mul_sub,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  omega

end ThreePlane.Profile
