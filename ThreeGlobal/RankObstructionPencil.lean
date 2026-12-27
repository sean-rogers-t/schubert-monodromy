module

public import ThreeGlobal.RankObstructionGauge
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# A pencil through an isotropic Schur family

When W is outside the orbit differential of M, the pair sM and
sM + W is perpendicular for all but finitely many constants s.
Replacing the missing column by W turns the exceptional values
into eigenvalues of a single endomorphism.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable [Fintype ι] {M W : Family a L}

theorem square_rank (M : Family a L) (hq : euler (asInt a) (asInt a) = 0) :
    finrank L (VertexMaps a a L) = finrank L (ArrowMaps a a L) := by
  rw [finrank_delta M M,sub_eq_zero] at hq
  exact_mod_cast hq

theorem Schur.outside (h : Schur M) (ha : Live a) (hq : euler (asInt a) (asInt a) = 0) :
    ∃ W : Family a L, W ∉ LinearMap.range (delta M M) := by
  by_contra! hn
  have hr : LinearMap.range (delta M M) = ⊤ := top_unique fun x _ => hn x
  have ht := h.finrank_range ha
  rw [hr,finrank_top,square_rank M hq] at ht
  omega

private theorem kernel_step {V U : Type} [AddCommGroup V] [Module L V] [AddCommGroup U]
    [Module L U] [FiniteDimensional L V] [FiniteDimensional L U] (d C : V →ₗ[L] U)
    (u : V) (l : V →ₗ[L] L) (hu : d u = 0) (hl : l u = 1)
    (hker : ∀ x, d x = 0 → ∃ t : L, x = t • u)
    (hc : C u ∉ LinearMap.range d) (he : finrank L V = finrank L U) :
    ∃ S : Set L, S.Finite ∧ ∀ s ∉ S, ∀ x, s • d x = C x → x = 0 := by
  let P := d + l.smulRight (C u)
  have ep (x) : P x = d x + (l x) • (C u) := rfl
  have pi : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    rw [ep] at hx
    have z : l x = 0 := by
      by_contra nz
      apply hc
      refine ⟨-(l x)⁻¹ • x,?_⟩
      rw [map_smul,eq_neg_of_add_eq_zero_left hx,neg_smul,smul_neg,neg_neg,
        inv_smul_smul₀ nz]
    rw [z,zero_smul,add_zero] at hx
    obtain ⟨t,rfl⟩ := hker _ hx
    rw [map_smul,hl,smul_eq_mul,mul_one] at z
    rw [z,zero_smul]
  let e := LinearEquiv.ofBijective P
    ⟨pi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp pi⟩
  let A : Module.End L V := e.symm.toLinearMap.comp C
  have ea (x) : e (A x) = C x := e.apply_symm_apply _
  have eu : e u = C u := by change P u = _; rw [ep,hu,hl,zero_add,one_smul]
  have au : A u = u := e.injective ((ea u).trans eu.symm)
  refine ⟨insert 1 {s | A.HasEigenvalue s},A.finite_hasEigenvalue.insert _,?_⟩
  intro s hs x hx
  have ax : A x = s • x - (s * l x) • u := by
    apply e.injective
    rw [ea,← hx,map_sub,map_smul,map_smul,eu]
    change s • d x = s • P x - _
    rw [ep,smul_add,mul_smul,add_sub_cancel_right]
  have fix : A x = x := by
    by_contra hn
    apply hs
    right
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := A x - x)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_,sub_ne_zero.mpr hn⟩
    rw [map_sub,smul_sub]
    conv_lhs => lhs; arg 2; rw [ax]
    rw [map_sub,map_smul,map_smul,au]
    conv_lhs => rhs; rw [ax]
    abel
  have z : d x = 0 := by
    have eg := congrArg d (fix.symm.trans ax)
    rw [map_sub,map_smul,map_smul,hu,smul_zero,sub_zero] at eg
    have hz : (s - 1) • d x = 0 := by rw [sub_smul,one_smul,← eg,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr fun e => hs (Or.inl e))
  rw [z,smul_zero] at hx
  apply e.injective
  rw [← fix,ea,← hx,map_zero]

private def rightAction (W : Family a L) : VertexMaps a a L →ₗ[L] ArrowMaps a a L where
  toFun X e := W e * X (armSource e)
  map_add' X Y := by funext e; simp only [Pi.add_apply, Matrix.mul_add]
  map_smul' t X := by funext e; simp only [Pi.smul_apply,RingHom.id_apply, Matrix.mul_smul]

theorem Schur.pencil (h : Schur M) (ha : Live a) (hq : euler (asInt a) (asInt a) = 0)
    (hw : W ∉ LinearMap.range (delta M M)) :
    ∃ S : Set L, S.Finite ∧ ∀ s ∉ S, Perp (s • M) (s • M + W) := by
  obtain ⟨v,hv⟩ := ha
  let i : Fin (a v) := ⟨0,hv⟩
  let l : VertexMaps a a L →ₗ[L] L :=
    ⟨⟨fun X => X v i i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have h1 : l 1 = 1 := Matrix.one_apply_eq i
  have hc : rightAction W 1 = W := by
    funext e
    exact Matrix.mul_one _
  obtain ⟨S,hs,hx⟩ := kernel_step (delta M M) (rightAction W) 1 l
    (delta_zero.mpr (Intertwines.id M)) h1 (fun X f => h X (delta_zero.mp f))
    (by rw [hc]; exact hw) (square_rank M hq)
  refine ⟨S,hs,fun s hS => ?_⟩
  have inj : Function.Injective (delta (s • M) (s • M + W)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hX
    apply hx s hS
    funext t
    have eq := delta_zero.mp hX t
    simp only [Pi.add_apply,Pi.smul_apply,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul] at eq
    rw [Pi.smul_apply,delta_apply,smul_sub,eq,add_sub_cancel_left]
    rfl
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (square_rank M hq)).mp inj⟩

end ThreePlane.Exchange.Obstruction
