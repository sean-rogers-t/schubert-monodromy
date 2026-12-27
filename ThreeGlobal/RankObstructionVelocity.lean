module

public import ThreeGlobal.RankObstructionComplete
public import ThreeGlobal.RankObstructionSpecial
import ThreeGlobal.ExchangeExampleData

/-!
# Testing genericity by vertex velocities

Fresh basis entries make it possible to vary the orbit directions
independently of any given variation of the family.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Cardinal

variable {K : Type} [Field K] [Algebra K L]

def Velocity (K : Type) [Field K] [Algebra K L] (M : Family a L) : Prop :=
  ∀ U : Family a L, ∃ (D : Derivation K L L) (X : VertexMaps a a L),
    ∀ e, (M e).map D + delta M M X e = U e

private theorem leibniz {r s t : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin r) (Fin s) L) (B : Matrix (Fin s) (Fin t) L) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,D.leibniz,
    smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem differential (M N : Family a L) (D : Derivation K L L) (g : Frames a L)
    (X : VertexMaps a a L) (hg : ∀ v, (g v).val.map D = (g v).val * X v)
    (hn : ∀ e, (M e).map D + delta M M X e = N e) (e : ArmArrow ι n) :
    (rebase g M e).map D = rebase g N e := by
  have h := congrArg (fun A => A.map D) (rebase_intertwines g M e).symm
  simp only [leibniz,hg] at h
  rw [← Matrix.mul_assoc (rebase g M e),← rebase_intertwines g M e,
    Matrix.mul_assoc _ (X (armTarget e)),Matrix.mul_assoc _ (M e) (X _),
    ← Matrix.mul_add,← eq_sub_iff_add_eq,← Matrix.mul_sub] at h
  have hx : X (armTarget e) * M e + (M e).map D - M e * X (armSource e) = N e := by
    rw [← hn,delta_apply]
    abel
  rw [hx,rebase_intertwines g N e] at h
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using
    congrArg (fun A => A * ((g (armSource e))⁻¹).val) h

variable [CharZero K] [Fintype ι]

private theorem frame_velocity {g : Frames a L} (hi : AlgebraicIndependent K (frameValues g))
    (Z : VertexMaps a a L) :
    ∃ D : Derivation K L L, ∀ v, (g v).val.map D = Z v := by
  classical
  let : Fintype (FrameIndex a) := Fintype.ofFinite _
  obtain ⟨D,hd⟩ := Four.Data.independent_iff.mp hi
    (fun i : FrameIndex a => Z i.1 i.2.1 i.2.2)
  refine ⟨D,fun v => ?_⟩
  ext i j
  exact hd ⟨v,i,j⟩

theorem general_of_velocity (big : ℵ₀ ≤ Algebra.trdeg K L)
    {M : Family a L} (h : Velocity K M) : General K M := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  let E := IntermediateField.adjoin K (Set.range (values M))
  obtain ⟨z,hz⟩ := fresh_over (FrameIndex a) big (values M)
  obtain ⟨g,rfl⟩ := realize_frames hz
  refine ⟨g,(algebraicIndependent_iff_separating_derivations _).mpr ?_⟩
  intro i
  let T : Family a L := fun e => Matrix.of fun r s =>
    if (⟨e,r,s⟩ : Index a) = i then 1 else 0
  obtain ⟨N,hN⟩ := rebase_onto g T
  obtain ⟨D,X,hx⟩ := h N
  obtain ⟨F,hF⟩ := frame_velocity hz (fun v => (g v).val * X v - (g v).val.map D)
  let δ := D + F.restrictScalars K
  have hg (v) : (g v).val.map δ = (g v).val * X v := by
    ext r s
    have ht := congrArg (fun A => A r s) (hF v)
    change D _ + F _ = _
    simp only [Matrix.map_apply,Matrix.sub_apply] at ht
    rw [ht,add_sub_cancel]
  have hn (e) : (M e).map δ + delta M M X e = N e := by
    have eq : (M e).map δ = (M e).map D := by
      ext r s
      let u : E := ⟨M e r s,IntermediateField.subset_adjoin K _ ⟨⟨e,r,s⟩,rfl⟩⟩
      change D _ + F (algebraMap E L u) = _
      rw [F.map_algebraMap,add_zero]
      rfl
    rw [eq,hx]
  have hd (j : Index a) : δ (values (rebase g M) j) = if j = i then 1 else 0 := by
    have e := differential M N δ g X hg hn j.1
    rw [hN] at e
    exact congrArg (fun A => A j.2.1 j.2.2) e
  exact ⟨δ,by simp [hd],fun j hj => by simp [hd,hj]⟩

theorem supplements_derivative {M W : Family a L} (h : Supplements M W)
    (hk : ∀ i, values M i ∈ Set.range (algebraMap K L))
    {g : Frames a L} (hi : AlgebraicIndependent K (frameValues g)) (v : Index a → L) :
    ∃ (D : Derivation K L L) (t : L),
      ∀ i, D (values (rebase g M) i) + t * values (rebase g W) i = v i := by
  let U : Family a L := fun e => Matrix.of (fun r s => v ⟨e,r,s⟩)
  obtain ⟨N,hN⟩ := rebase_onto g U
  obtain ⟨X,t,hx⟩ := h N
  obtain ⟨D,hd⟩ := frame_velocity hi (fun v => (g v).val * X v)
  have hn (e) : (M e).map D + delta M M X e = delta M M X e := by
    have z : (M e).map D = 0 := by
      ext r s
      obtain ⟨x,hx⟩ := hk ⟨e,r,s⟩
      change algebraMap K L x = M e r s at hx
      rw [Matrix.map_apply,← hx,D.map_algebraMap,Matrix.zero_apply]
    rw [z,zero_add]
  refine ⟨D,t,fun i => ?_⟩
  have eq := differential M (delta M M X) D g X hd hn i.1
  have hu : rebase g (delta M M X) i.1 + t • rebase g W i.1 = U i.1 := by
    rw [← hN,← hx]
    simp only [rebase,Pi.add_apply,Pi.smul_apply,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [← eq] at hu
  exact congrArg (fun A => A i.2.1 i.2.2) hu

end ThreePlane.Exchange.Obstruction
