module

public import ThreeGlobal.DisjointMerge
public import ThreeGlobal.DisjointAdapt

/-!
# Dominance of each of the two relaxed patterns

Use an arbitrary solution over the generic point. Complete its arms
to the double dimensions and adapt the bases to the indicated side.
The complementary planes need only map into the enlarged spaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Motion

open Matrix Module ThreePlane.Pair

variable {ι K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {n k : ℕ} {h : ι → Fin (n+1) → ℕ}

def plane (E : Type) [Field E] (h : ι → Fin (n+1) → ℕ) (k : ℕ)
    (c : Bool) (v : ArmVertex ι n) :=
  coordinatePlane E (armDim v) (part h k c v)

private theorem match_plane (c : Bool) (f : Feasible h k (fun _ => 0)) (v) :
    Good (armRank h k v) (plane E h k c v) ∧
    Good (armRank h k v) (plane E h k (!c) v) ∧
    finrank E ↥(plane E h k c v ⊓ plane E h k (!c) v) = 0 := by
  obtain ⟨hl,hr,hi⟩ := support_ranks E h k (fun _ => 0) f v
  cases c
  · exact ⟨hl,hr,hi⟩
  · rw [inf_comm]
    exact ⟨hr,hl,hi⟩

private theorem single {c : Bool} {v : ArmVertex ι n} {j : Fin (armDim v)}
    (hj : part h k c v j.val) :
    (Pi.single j 1 : Fin (armDim v) → E) ∈ plane E h k c v := by
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ j from fun he => hi (he.symm ▸ hj)) _

private theorem loose_of_carries {c : Bool} {M : Motions ι n E}
    (H : ∀ b, Carries (M b) (plane E h k c (armSource b)) (plane E h k c (armTarget b)))
    (P : ∀ b, Carries (M b) (plane E h k (!c) (armSource b))
       (plane E h k c (armTarget b) ⊔ plane E h k (!c) (armTarget b))) :
    Supported (loose h k c) M := by
  intro b i j hij
  constructor
  · intro hj
    by_contra hi
    have he := H b _ (single hj) i hi
    rw [Matrix.mulVec_single_one] at he
    exact hij he
  intro hj
  by_contra! hi
  have hu := P b _ (single hj)
  rw [Matrix.mulVec_single_one] at hu
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hu
  have ht := congrFun he i
  rw [Pi.add_apply, hu i hi.1, hv i hi.2, zero_add] at ht
  exact hij ht.symm

private theorem inverse_carries {a b : ℕ} (g : GeneralLinearGroup (Fin a) E)
    (f : GeneralLinearGroup (Fin b) E)
    {M : Matrix (Fin b) (Fin a) E} {U : Submodule E (Fin a → E)}
    {V : Submodule E (Fin b → E)}
    (hm : Carries M (U.map g.val.mulVecLin) (V.map f.val.mulVecLin)) :
    Carries ((f⁻¹).val * M * g.val) U V := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hm _ ⟨x,hx,rfl⟩
  change f.val *ᵥ y = M *ᵥ g.val *ᵥ x at he
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec,
    Units.inv_mul, Matrix.one_mulVec]
  exact hy

theorem loose_regular [CharZero K] [Fintype ι]
    {x : Vars ι n → L} (hi : AlgebraicIndependent K x)
    {g : Bases ι n L} (hg : ∀ v, (g v).val = vertexMatrix x v)
    (z : ChainPair h k E) (ha : AlgebraicIndependent K (entries z.ar))
    (f : Feasible h k (fun _ => 0)) (hn : n = k + k)
    (hm : ∀ b : ArmArrow ι n, armRank h k (armSource b) ≤ armRank h k (armTarget b))
    (c : Bool) : Regular (loose h k c) (mask (loose h k c) x) := by
  obtain ⟨P,hp,hd,hb⟩ := exists_second_chain z f hn hm
  have matchV (v) : ∃ u : GeneralLinearGroup (Fin (armDim v)) E,
      (plane E h k c v).map u.val.mulVecLin = z.leftAt v ∧
      (plane E h k (!c) v).map u.val.mulVecLin = P v := by
    obtain ⟨h₁,h₂,he⟩ := match_plane (E := E) c f v
    apply align_planes (finrank_of_good h₁) (finrank_of_good h₂)
      (finrank_of_good (z.good_leftAt v)) (finrank_of_good (hp v))
    rw [he, (hd v).eq_bot, finrank_bot]
  choose u h₁ h₂ using matchV
  obtain ⟨M,he⟩ := act_surjective u z.matrixAt
  have he' (b) : M b =
      ((u (armTarget b))⁻¹).val * z.matrixAt b * (u (armSource b)).val := by
    rw [← he, Matrix.mul_assoc, act_eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hs : Supported (loose h k c) M := by
    apply loose_of_carries
    · intro b
      rw [he']
      apply inverse_carries
      rw [h₁,h₁]
      exact z.carries_leftAt b
    intro b
    rw [he']
    apply inverse_carries
    rw [Submodule.map_sup, h₂, h₁, h₂]
    exact hb b
  apply regular_of_independent (K := K) (g := g)
  apply generic_act hi hg (u := u) hs
  rw [he]
  have hv : values z.matrixAt = entries z.ar := by
    funext t
    rw [entries,matrixOf_pair]
    rfl
  rwa [hv]

end ThreePlane.Profile.Motion
