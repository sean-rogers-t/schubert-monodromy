module

public import ThreeGlobal.ExchangeObserveScale
public import ThreeGlobal.RealizeAlongLine

/-!
# Semistability and invariance under extensions of weight zero
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ} [Fintype ι]

variable {e : J ≃ Block.Index a ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
  {X : VertexMaps a a L} {I : Subspaces a L} {M Z : Family a L}

variable [Infinite L]

namespace Covariant

private theorem punctured {f g : Polynomial L}
    (h : ∀ t : L, t ≠ 0 → f.eval t = g.eval t) : f.eval 0 = g.eval 0 := by
  have eq := Polynomial.eq_of_infinite_eval_eq f g
    ((Set.finite_singleton (0 : L)).infinite_compl.mono (fun t ht => h t ht))
  rw [eq]

private theorem regular {f : Polynomial L} {w : ℤ} {c : L}
    (h : ∀ t : L, t ≠ 0 → f.eval t = t ^ w * c) :
    (w < 0 → c = 0) ∧ (w = 0 → f.eval 0 = c) ∧ (0 < w → f.eval 0 = 0) := by
  refine ⟨fun hw => ?_,fun hw => ?_,fun hw => ?_⟩
  · have e : (Polynomial.X ^ (-w).toNat * f).eval 0 = (Polynomial.C c).eval 0 := by
      apply punctured
      intro t ht
      rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,h t ht,← mul_assoc,
        ← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -w),← zpow_add₀ ht,
        neg_add_cancel,zpow_zero,one_mul,Polynomial.eval_C]
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      zero_pow (by omega : (-w).toNat ≠ 0),zero_mul,Polynomial.eval_C] at e
    exact e.symm
  · rw [← (show (Polynomial.C c).eval 0 = c from Polynomial.eval_C)]
    exact punctured fun t ht => by rw [h t ht,hw,zpow_zero,one_mul,Polynomial.eval_C]
  have e : f.eval 0 = (Polynomial.X ^ w.toNat * Polynomial.C c).eval 0 := by
    apply punctured
    intro t ht
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,h t ht,
      ← zpow_natCast,Int.toNat_of_nonneg hw.le,Polynomial.eval_C]
  rwa [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    zero_pow (by omega : w.toNat ≠ 0),zero_mul] at e

private theorem at_zero (h : Covariant L e p σ)
    (d : Projection ⊥ I X) (u : Intertwines M M X) (z : Window I I Z) :
    (characterWeight σ (ranks I) < 0 → plug K e (values (M+Z)) p = 0) ∧
    (characterWeight σ (ranks I) = 0 → plug K e (values M) p = plug K e (values (M+Z)) p) ∧
    (0 < characterWeight σ (ranks I) → plug K e (values M) p = 0) := by
  have pt (y : T → L) :
      (characterWeight σ (ranks I) < 0 → MvPolynomial.eval y (plug K e (values (M+Z)) p) = 0) ∧
      (characterWeight σ (ranks I) = 0 → MvPolynomial.eval y (plug K e (values M) p) =
        MvPolynomial.eval y (plug K e (values (M+Z)) p)) ∧
      (0 < characterWeight σ (ranks I) → MvPolynomial.eval y (plug K e (values M) p) = 0) := by
    obtain ⟨f,hf⟩ := Realize.polynomial_line (MvPolynomial.map (algebraMap K L) p)
      ((Sum.elim (values M) y) ∘ e) ((Sum.elim (values Z) 0) ∘ e)
    have eq (t : L) : f.eval t = MvPolynomial.eval y (plug K e (values (M+t • Z)) p) := by
      have same : (Sum.elim (values M) y) ∘ e + t • ((Sum.elim (values Z) 0) ∘ e) =
          (Sum.elim (values (M+t • Z)) y) ∘ e := by
        funext i
        simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply]
        cases e i
        · rfl
        simp
      rw [hf,same,eval_plug,MvPolynomial.eval_map]
      rfl
    have eq₀ := eq 0
    rw [zero_smul,add_zero] at eq₀
    rw [← eq₀]
    apply regular
    intro t ht
    rw [eq,h.dilate d u z ht,map_mul,MvPolynomial.eval_C]
  refine ⟨fun hw => MvPolynomial.funext fun y => ?_,fun hw => MvPolynomial.funext fun y => ?_,
    fun hw => MvPolynomial.funext fun y => ?_⟩
  · rw [map_zero]
    exact (pt y).1 hw
  · exact (pt y).2.1 hw
  rw [map_zero]
  exact (pt y).2.2 hw

/-- A nonvanishing coefficient vector at a split object detects weight zero
on the image of the splitting projector. -/
theorem weight_zero (h : Covariant L e p σ)
    (nz : plug K e (values M) p ≠ 0) (U : VertexMaps a a L)
    (proj : Projection ⊥ I U) (hu : Intertwines M M U) :
    characterWeight σ (ranks I) = 0 := by
  have g := h.at_zero proj hu (Window.zero I I)
  rw [add_zero] at g
  exact le_antisymm (le_of_not_gt (fun k => nz (g.2.2 k)))
    (le_of_not_gt (fun k => nz (g.1 k)))

theorem semi (h : Covariant L e p σ)
    (nz : plug K e (values M) p ≠ 0) : Semistable (characterWeight σ) M := by
  constructor
  · intro U k
    obtain ⟨P,d⟩ := projection_exists (show ⊥ ≤ U from bot_le)
    obtain ⟨N,W,u,z,rfl⟩ := d.extension k
    exact le_of_not_gt fun bad => nz ((h.at_zero d u z).1 bad)
  apply h.weight_zero nz 1 _ (Intertwines.id M)
  constructor
  · constructor
    · intro v x hx
      rw [show x = 0 from hx,mulVec_zero]
    exact fun _ _ => Submodule.mem_top
  · intro v x
    rw [Pi.one_apply,one_mulVec]
  intro v x _
  rw [Pi.one_apply,one_mulVec,sub_self]
  exact Submodule.zero_mem _

/-- This is equality of coefficient *vectors*, even at a common zero. -/
theorem split (h : Covariant L e p σ) (k : Cut (characterWeight σ) M I)
    (z : Window I I Z) :
    plug K e (values (M+Z)) p = plug K e (values M) p := by
  obtain ⟨P,d⟩ := projection_exists (show ⊥ ≤ I from bot_le)
  obtain ⟨N,W,u,j,rfl⟩ := d.extension k.keep
  rw [add_assoc,← (h.at_zero d u (j.add z le_rfl le_rfl)).2.1 k.zero,
    ← (h.at_zero d u j).2.1 k.zero]

end Covariant

end ThreePlane.Exchange.Obstruction
