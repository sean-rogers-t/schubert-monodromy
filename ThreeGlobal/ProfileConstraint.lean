module

public import ThreeGlobal.ProfileEuler
public import ThreeGlobal.ProfileStableRank
public import ThreeGlobal.ProfileVelocity

/-!
# Necessary dimension inequalities for independent arrows

For any linear conditions on a matrix between two vertices, collect the
conditions on the changes of basis and on the motions of the arrows.
Surjectivity on the quotients bounds their total codimensions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix Module ThreePlane.Pair

section Algebra

variable {L V W : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]

theorem quotient_bound (f : V →ₗ[L] W) (A : Submodule L V) (B : Submodule L W)
    (ha : ∀ x ∈ A, f x ∈ B) (hb : ∀ y, ∃ x, y - f x ∈ B) :
    (finrank L W : ℤ) - finrank L B ≤ (finrank L V : ℤ) - finrank L A := by
  let g := B.mkQ.comp f
  have hsurj : Function.Surjective g := by
    intro w
    obtain ⟨y,rfl⟩ := B.mkQ_surjective w
    obtain ⟨x,hx⟩ := hb y
    exact ⟨x,((Submodule.Quotient.eq B).mpr hx).symm⟩
  have hk : A ≤ g.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change B.mkQ (f x) = 0
    exact (Submodule.Quotient.mk_eq_zero B).mpr (ha x hx)
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  have := Submodule.finrank_mono hk
  have := B.finrank_quotient_add_finrank
  omega

theorem pi_codimension {α : Type} [Fintype α] {M : α → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module L (M i)] [∀ i, FiniteDimensional L (M i)]
    (p : ∀ i, Submodule L (M i)) :
    (finrank L (∀ i, M i) : ℤ) - finrank L (Submodule.pi Set.univ p) =
      ∑ i, ((finrank L (M i) : ℤ) - finrank L (p i)) := by
  let e : (∀ i, p i) ≃ₗ[L] ↥(Submodule.pi Set.univ p) :=
    { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).property⟩
      invFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq, finrank_pi_fintype, finrank_pi_fintype, Finset.sum_sub_distrib,
    Nat.cast_sum, Nat.cast_sum]

end Algebra

variable {L ι : Type} [Field L] {n : ℕ}

/-- Motion from changing all vertex bases. -/
def delta (ar : ι → Arrows n L) : Changes ι n L →ₗ[L] Motions ι n L where
  toFun := deltaAt ar
  map_add' X Y := by
    funext b
    simp only [deltaAt, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c X := by
    funext b
    simp only [deltaAt, Pi.smul_apply, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

abbrev System (ι : Type) (n : ℕ) (L : Type) [Field L] :=
  ∀ u v : ArmVertex ι n, Submodule L (Matrix (Fin (armDim v)) (Fin (armDim u)) L)

def coRank (C : System ι n L) (u v : ArmVertex ι n) : ℤ :=
  (armDim u : ℤ) * armDim v - finrank L (C u v)

def excess [Fintype ι] (C : System ι n L) : ℤ :=
  (∑ v : ArmVertex ι n, coRank C v v) -
    ∑ b : ArmArrow ι n, coRank C (armSource b) (armTarget b)

theorem coRank_eq (C : System ι n L) (u v : ArmVertex ι n) :
    ((finrank L (Matrix (Fin (armDim v)) (Fin (armDim u)) L) : ℤ) - finrank L (C u v)) =
      coRank C u v := by
  rw [coRank,finrank_matrix,finrank_self,mul_one,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,mul_comm]

theorem excess_nonneg [Fintype ι] (C : System ι n L) (ar : ι → Arrows n L)
    (h : ∀ X : Changes ι n L, (∀ v, X v ∈ C v v) →
      ∀ b, deltaAt ar X b ∈ C (armSource b) (armTarget b))
    (surj : ∀ N : Motions ι n L, ∃ X, ∀ b, N b - deltaAt ar X b ∈ C (armSource b) (armTarget b)) :
    0 ≤ excess C := by
  let A : Submodule L (Changes ι n L) := Submodule.pi Set.univ (fun v => C v v)
  let B : Submodule L (Motions ι n L) :=
    Submodule.pi Set.univ (fun b => C (armSource b) (armTarget b))
  have le : (finrank L (Motions ι n L) : ℤ) - finrank L B ≤
      (finrank L (Changes ι n L) : ℤ) - finrank L A := by
    apply quotient_bound (delta ar) A B
    · exact fun X hx b _ => h X (fun v => hx v (Set.mem_univ v)) b
    intro N
    obtain ⟨X,hX⟩ := surj N
    exact ⟨X,fun b _ => hX b⟩
  unfold A B at le
  rw [pi_codimension,pi_codimension] at le
  simp only [coRank_eq] at le
  exact sub_nonneg.mpr le

end ThreePlane.Profile
