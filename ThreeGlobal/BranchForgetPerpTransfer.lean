module

public import ThreeGlobal.BranchForgetPerp
public import ThreeGlobal.BranchForgetPick

/-!
# The two-block differential depends only on the residue ideal
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch Obstruction Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {a b : ArmVertex ι n → ℕ} {M : Family a L} {N : Family b L}

namespace Obstruction

variable [Fintype ι]

theorem Perp.overfield (h : Perp M N) (f : L →ₐ[K] E) :
    Perp (fun e => (M e).map f) (fun e => (N e).map f) := by
  let : Algebra L E := f.toRingHom.toAlgebra
  apply perp_of_no_maps h.euler_eq
  intro X hx
  have eq (D : E →ₗ[L] L) : (fun v => (X v).map D) = (0 : VertexMaps a b L) := by
    apply (perp_iff.mp h).1
    intro e
    have d (x : E) (c : L) : D (f c * x) = c * D x := D.map_smul c x
    have d' (x : E) (c : L) : D (x * f c) = D x * c := by rw [mul_comm,d,mul_comm]
    ext i j
    have t := congrArg (fun A => D (A i j)) (hx e)
    simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,d,d'] at t
    exact t
  obtain ⟨p,hp⟩ := (Algebra.linearMap L E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have ep : p 1 = 1 := by
    have e : p (f 1) = 1 := DFunLike.congr_fun hp 1
    rwa [map_one] at e
  funext v
  ext i j
  change X v i j = 0
  by_contra hn
  let z := (X v i j)⁻¹
  let D := p.comp (LinearMap.mul L E z)
  have e : p ((X v i j)⁻¹ * X v i j) = 0 := congrArg (fun U => U v i j) (eq D)
  exact one_ne_zero ((ep.symm.trans (congrArg p (inv_mul_cancel₀ hn).symm)).trans e)

theorem Perp.of_overfield (f : L →ₐ[K] E)
    (h : Perp (fun e => (M e).map f) (fun e => (N e).map f)) : Perp M N := by
  apply perp_of_no_maps h.euler_eq
  intro X hx
  have eq := (perp_iff.mp h).1 (fun v => (X v).map f) (by
    intro e
    rw [← Matrix.map_mul,← Matrix.map_mul,hx e])
  funext v
  apply Matrix.map_injective f.injective
  change (X v).map f = (0 : Matrix _ _ L).map f
  rw [Matrix.map_zero _ (map_zero f)]
  exact congrFun eq v

theorem Perp.of_ideal (h : Perp M N) {P : Family a E} {Q : Family b E}
    (eq : entryIdeal K (Sum.elim (values P) (values Q)) =
      entryIdeal K (Sum.elim (values M) (values N))) :
    Perp P Q := by
  obtain ⟨T,_,_,_,i,j,_⟩ := common_overfield K L E
  have e := (entryIdeal_map _ j).trans (eq.trans (entryIdeal_map _ i).symm)
  obtain ⟨σ,hσ⟩ := ThreePlane.Moving.move_tuple_of_ker e
  let f := σ.toAlgHom.comp j
  have p : (fun e => (P e).map f) = (fun e => (M e).map i) :=
    funext fun e => Matrix.ext fun x y => hσ (.inl ⟨e,x,y⟩)
  have q : (fun e => (Q e).map f) = (fun e => (N e).map i) :=
    funext fun e => Matrix.ext fun x y => hσ (.inr ⟨e,x,y⟩)
  apply Perp.of_overfield f
  rw [p,q]
  exact h.overfield i

end Obstruction

end ThreePlane.Exchange
