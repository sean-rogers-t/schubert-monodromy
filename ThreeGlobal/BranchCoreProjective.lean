module

public import ThreeGlobal.BranchCoreDuo

/-!
# Normalized differences of integral projectors are tangent vectors
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}



open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo


def diff (d : Duo f j ρ X) : Changes ι n R := fun v =>
  d.g.splitProj d.V v - d.g.splitProj d.U v

structure Normalized (d : Duo f j ρ X) (u : R) where
  Z : Changes ι n R
  eq : ∀ v, d.diff v = u • Z v

namespace Normalized

variable {d : Duo f j ρ X} {u : R}

def vel (z : d.Normalized u) : Changes ι n E := fun v => (z.Z v).map ρ

def rev (z : d.Normalized u) (iv : Function.Involutive (action K ar r f)) :
    (d.rev iv).Normalized u := ⟨-z.Z, fun v => by
  change d.g.splitProj d.U v - d.g.splitProj d.V v = u • -(z.Z v)
  rw [smul_neg,← z.eq,diff,neg_sub]⟩

@[simp] theorem rev_vel (z : d.Normalized u) (iv : Function.Involutive (action K ar r f)) :
    (z.rev iv).vel = -z.vel := by
  funext v
  ext i k
  exact map_neg ρ _

variable [IsDomain R]

theorem nontrivial (z : d.Normalized u) (hu : u ≠ 0)
    (ne : z.vel ≠ 0) : z.vel ∉ linearSystem d.special d.special := by
  intro h
  apply ne
  funext v
  let P := d.g.splitProj d.U v
  have l : P * z.Z v = 0 := by
    apply smul_right_injective _ hu
    change u • (P * z.Z v) = u • (0 : Matrix _ _ R)
    rw [smul_zero,← Matrix.mul_smul,← z.eq,diff,Matrix.mul_sub,
      PacketChart.proj_absorb, PacketChart.proj_absorb,sub_self]
  have r : z.Z v * P = z.Z v := by
    apply smul_right_injective _ hu
    change u • (z.Z v * P) = u • z.Z v
    rw [← Matrix.smul_mul,← z.eq,diff,Matrix.sub_mul,
      PacketChart.proj_absorb, PacketChart.proj_absorb]
  have l' : P.map ρ * z.vel v = 0 := by
    rw [vel,← Matrix.map_mul,l,Matrix.map_zero _ (map_zero _)]
  have r' : z.vel v * P.map ρ = z.vel v := by
    rw [vel,← Matrix.map_mul,r]
  unfold P at l' r'
  rw [PacketChart.proj_map] at l' r'
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Fin (armDim v) → E := Pi.single i 1
  let V := fun w => (d.U w).map ρ
  have a := h v (Set.mem_univ _) _ (PacketChart.proj_mem V v x)
  rw [mulVec_mulVec,r'] at a
  have b := PacketChart.proj_fix V v _ a
  rw [mulVec_mulVec,l',zero_mulVec] at b
  exact b.symm.trans (zero_mulVec _).symm

omit [IsDomain R] in
private theorem carries (U : d.g.Graphs R) (h : preserved ar (d.g.evalAt U j))
    (hj : Function.Injective j) (b : ArmArrow ι n)
    (M : Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) R)
    (hm : M.map j = matrixOf ar b) :
    d.g.splitProj U (armTarget b) * (M * d.g.splitProj U (armSource b)) =
      M * d.g.splitProj U (armSource b) := by
  let V := fun w => (U w).map j
  have a : (d.g.splitProj U (armTarget b) * (M * d.g.splitProj U (armSource b))).map j =
      (M * d.g.splitProj U (armSource b)).map j := by
    rw [Matrix.map_mul,Matrix.map_mul,hm,PacketChart.proj_map,PacketChart.proj_map]
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact PacketChart.proj_fix V _ _ (h b _ (PacketChart.proj_mem V _ _))
  exact Matrix.ext fun i k => hj (congrFun (congrFun a i) k)

omit [IsDomain R] in
private theorem apply_eq {H : Submodule E (Fin m → E)} {G : Submodule E (Fin n → E)}
    (M : Matrix (Fin n) (Fin m) E)
    (P Z : Matrix (Fin m) (Fin m) E) (Q T : Matrix (Fin n) (Fin n) E)
    (hp : ∀ x ∈ H, P *ᵥ x = x) (hq : ∀ y, Q *ᵥ y ∈ G)
    (e : Q * (M * Z) + T * (M * P) = M * Z) :
    T * M - M * Z ∈ stable H G := by
  intro x hx
  have h := congrArg (fun B => B *ᵥ x) e
  change (Q * (M * Z) + T * (M * P)) *ᵥ x = (M * Z) *ᵥ x at h
  rw [add_mulVec,← mulVec_mulVec x Q (M*Z),← mulVec_mulVec x T (M*P),← mulVec_mulVec x M P,hp _ hx,
    mulVec_mulVec x T M] at h
  rw [sub_mulVec,← h, add_comm, sub_add_cancel_left]
  exact G.neg_mem (hq _)

theorem tangent (z : d.Normalized u) (hu : u ≠ 0) (hj : Function.Injective j)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a) :
    z.vel ∈ tangents a d.special := by
  intro b _
  let M := Matrix.of fun i k => x ⟨b,i,k⟩
  have hm : M.map j = matrixOf ar b := Matrix.ext fun i k => congrFun ex ⟨b,i,k⟩
  have em : M.map ρ = matrixOf a b := Matrix.ext fun i k => congrFun ey ⟨b,i,k⟩
  let P := d.g.splitProj d.U
  let Q := d.g.splitProj d.V
  have l := carries (d := d) d.U (d.first.symm ▸ X.property.1) hj b M hm
  have s := carries (d := d) d.V (d.second.symm ▸ (action K ar r f X).property.1) hj b M hm
  have id : Q (armTarget b) * (M * z.Z (armSource b)) +
      z.Z (armTarget b) * (M * P (armSource b)) = M * z.Z (armSource b) := by
    apply smul_right_injective _ hu
    change u • (_ + _) = u • (_ * _)
    rw [smul_add,← Matrix.mul_smul,← Matrix.mul_smul,← Matrix.smul_mul,
      ← z.eq,← z.eq]
    unfold diff P Q
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,l,s]
    abel
  have v := congrArg (fun A => A.map ρ) id
  unfold P Q at v
  simp only [Matrix.map_add _ (map_add ρ), Matrix.map_mul,em, PacketChart.proj_map,
    funext d.same] at v
  let V := fun w => (d.U w).map ρ
  exact apply_eq (matrixOf a b) (d.g.splitProj V (armSource b))
    ((z.Z (armSource b)).map ρ) (d.g.splitProj V (armTarget b))
    ((z.Z (armTarget b)).map ρ) (PacketChart.proj_fix V _)
    (PacketChart.proj_mem V _) v

end Normalized

end Duo

end Branch

end ThreePlane.Exchange
