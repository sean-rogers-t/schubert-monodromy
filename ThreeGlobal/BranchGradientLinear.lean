module

public import ThreeGlobal.BranchIncidence
import Schubert.PenSimpleGeneric

/-!
# Linearized rank incidence

The linearized intertwining equations give a necessary condition for
a velocity of the rank divisor. At a height-one point any proper
linear constraint on velocities is sufficient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n E}

namespace Branch.Incidence

theorem constraint [CharZero K] {I : Type} [Finite I] {x : I → E}
    (ht : (entryIdeal K x).height = 1) (W : Submodule E (I → E))
    (hn : W ≠ ⊤) (hd : ∀ D : Derivation K E E, D ∘ x ∈ W) (y : I → E) :
    y ∈ W ↔ ∃ D : Derivation K E E, D ∘ x = y := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨p,hp⟩ := entryIdeal_principal_of_height_le_one ht.le
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp (show p.vars ≠ ∅ from by
    intro h
    have eq := generator_eq_zero_of_vars_empty hp h
    exact Ideal.ne_bot_of_height_eq_one ht (hp.trans (Ideal.span_singleton_eq_bot.mpr eq)))
  let e : I → E := Pi.single i 1
  have aux (z : I → E) : ∃ c : E, ∃ D : Derivation K E E, z - c • e = D ∘ x := by
    have : CharZero E := Algebra.charZero_of_charZero K E
    obtain ⟨D,hD⟩ := Schubert.PenSimple.prescribe (independent_except_of_principal hp hi)
      (fun t => z t.val)
    refine ⟨z i - D (x i),D,funext fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      simp [e]
    simp only [Pi.sub_apply,Pi.smul_apply,e,Pi.single_eq_of_ne eq,smul_zero,sub_zero]
    exact (hD ⟨j,eq⟩).symm
  have miss : e ∉ W := by
    intro h
    apply hn
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨c,D,hc⟩ := aux z
    have hz : z - c • e ∈ W := hc.symm ▸ hd D
    simpa only [sub_add_cancel] using W.add_mem hz (W.smul_mem c h)
  constructor
  · intro hz
    obtain ⟨c,D,hc⟩ := aux y
    have h : y - c • e ∈ W := hc.symm ▸ hd D
    have z : c = 0 := by
      by_contra ne
      apply miss
      simpa only [sub_sub_cancel,inv_smul_smul₀ ne] using W.smul_mem c⁻¹ (W.sub_mem hz h)
    exact ⟨D,by simpa only [z,zero_smul,sub_zero] using hc.symm⟩
  rintro ⟨D,rfl⟩
  exact hd D

variable {h z : ArmVertex ι n → ℕ}

def blockAt (x : Index h → E) : Family h E :=
  fun e => Matrix.of fun i j => x ⟨e,i,j⟩

/-- Tangent directions for which the morphism lifts to first order. -/
def liftable (H : Family h E) (Z : Family z E) (M : VertexMaps h z E) :
    Submodule E (Index h ⊕ Index z → E) where
  carrier := {u | ∃ Y : VertexMaps h z E, ∀ e,
    M (armTarget e) * blockAt (h := h) (u ∘ Sum.inl) e -
      blockAt (h := z) (u ∘ Sum.inr) e * M (armSource e) =
      Y (armTarget e) * H e - Z e * Y (armSource e)}
  zero_mem' := by
    refine ⟨0,fun e => ?_⟩
    change M _ * 0 - 0 * M _ = 0 * _ - _ * 0
    simp
  add_mem' := by
    rintro u v ⟨Y,hY⟩ ⟨W,hW⟩
    refine ⟨Y + W,fun e => ?_⟩
    have add {d : ArmVertex ι n → ℕ} (f : Index d → Index h ⊕ Index z) :
        blockAt (h := d) ((u+v) ∘ f) = blockAt (u ∘ f) + blockAt (v ∘ f) := rfl
    rw [add,add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,
      Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,
      add_sub_add_comm,hY,hW,add_sub_add_comm]
  smul_mem' := by
    rintro c u ⟨Y,hY⟩
    refine ⟨c • Y,fun e => ?_⟩
    have smul {d : ArmVertex ι n → ℕ} (f : Index d → Index h ⊕ Index z) :
        blockAt (h := d) ((c • u) ∘ f) = c • blockAt (u ∘ f) := rfl
    rw [smul,smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      ← smul_sub,← smul_sub,hY]

theorem mem_liftable {H U : Family h E} {Z V : Family z E} {M : VertexMaps h z E} :
    Sum.elim (values U) (values V) ∈ liftable H Z M ↔
      ∃ Y : VertexMaps h z E, ∀ e, M (armTarget e) * U e - V e * M (armSource e) =
        Y (armTarget e) * H e - Z e * Y (armSource e) := Iff.rfl

theorem diff_product (D : Derivation K E E) {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) E) (B : Matrix (Fin m) (Fin n) E) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem diff_liftable {H : Family h E} {Z : Family z E} {M : VertexMaps h z E}
    (hm : Intertwines H Z M) (D : Derivation K E E) :
    D ∘ Sum.elim (values H) (values Z) ∈ liftable H Z M := by
  refine ⟨fun v => -(M v).map D,fun e => ?_⟩
  change M _ * (H e).map D - (Z e).map D * M _ = _
  have eq := congrArg (fun X => Matrix.map X D) (hm e)
  rw [diff_product,diff_product] at eq
  rw [Matrix.neg_mul,Matrix.mul_neg]
  linear_combination (norm := abel) eq

end Branch.Incidence

end ThreePlane.Exchange
