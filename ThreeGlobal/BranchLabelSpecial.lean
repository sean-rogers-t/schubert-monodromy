module

public import ThreeGlobal.BranchArrowMatch
public import ThreeGlobal.ExchangeIndependentEmbedding

/-!
# Algebraic functions on a generic incidence cannot separate along a common line
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


private theorem specializes (x : I → R) (f : R →ₐ[K] L) (j : R →ₐ[K] F)
    (hj : Function.Injective j) (hi : AlgebraicIndependent K (f ∘ x))
    (z : R) (ha : IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j z))
    (hz : f z = 0) : j z = 0 := by
  let y : Unit → R := fun _ => z
  have eq := specialized_kernel x y f j hj hi (fun _ => ha)
  have h : X (Sum.inr ()) ∈ (aeval (R := K) (f ∘ Sum.elim x y)).ker := by
    rw [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
    exact hz
  rw [eq,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X] at h
  exact h

theorem specializes_div (x : I → R) (f : R →ₐ[K] L) (j : R →ₐ[K] F)
    (hj : Function.Injective j) (hi : AlgebraicIndependent K (f ∘ x))
    (p q : R) (ha : IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j p / j q))
    (hp : f p = 0) (hq : f q ≠ 0) : p = 0 := by
  have : f.ker.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime f.ker
  let u := algebraMap R S
  have hf (y : f.ker.primeCompl) : IsUnit (f y.val) :=
    isUnit_iff_ne_zero.mpr (fun e => y.property (RingHom.mem_ker.mpr e))
  have hu (y : R) (h : f y ≠ 0) : y ≠ 0 := fun e => h (e ▸ map_zero f)
  have hb (y : f.ker.primeCompl) : IsUnit (j y.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff j hj).mpr (hu _ (hf y).ne_zero))
  let g : S →ₐ[K] L := IsLocalization.liftAlgHom hf
  let k : S →ₐ[K] F := IsLocalization.liftAlgHom hb
  have ge (z) : g (u z) = f z := IsLocalization.lift_eq hf _
  have ke (z) : k (u z) = j z := IsLocalization.lift_eq hb _
  have hk : Function.Injective k := by
    apply (IsLocalization.lift_injective_iff (S := S) (g := j.toRingHom) hb).mpr
    exact fun a b => ⟨fun e => (ke a).symm.trans ((congrArg k e).trans (ke b)),
      fun e => congrArg u (hj e)⟩
  have uq : IsUnit (u q) := IsLocalization.map_units S (⟨q,fun e => hq e⟩ : f.ker.primeCompl)
  obtain ⟨z,hz⟩ := (show u q ∣ u p from uq.dvd)
  have eq : k z = j p / j q := (eq_div_iff ((map_ne_zero_iff j hj).mpr (hu _ hq))).mpr (by
    rw [← ke,← ke,hz,map_mul,mul_comm])
  have hgz : g z = 0 := by
    have w := ge p
    rw [hz,map_mul,ge,hp] at w
    exact (mul_eq_zero.mp w).resolve_left hq
  have a : AlgebraicIndependent K (g ∘ (u ∘ x)) := by
    rwa [show g ∘ (u ∘ x) = f ∘ x from funext fun _ => ge _]
  have ha' : IsAlgebraic (Algebra.adjoin K (Set.range (k ∘ (u ∘ x)))) (k z) := by
    rwa [show k ∘ (u ∘ x) = j ∘ x from funext fun _ => ke _,eq]
  have e := specializes _ g k hk a z ha' hgz
  exact (map_eq_zero_iff j hj).mp (by rw [← ke,hz,map_mul,e,mul_zero])

theorem eval_comp (x : I → R) (j : R →ₐ[K] F) (p : MvPolynomial I K) :
    aeval (j ∘ x) p = j (aeval x p) :=
  DFunLike.congr_fun (comp_aeval x j).symm p

theorem algebraic_image (x : I → L) (f : L →ₐ[K] F) {z : L}
    (h : IsAlgebraic (Algebra.adjoin K (Set.range x)) z) :
    IsAlgebraic (Algebra.adjoin K (Set.range (f ∘ x))) (f z) := by
  let S := Algebra.adjoin K (Set.range x)
  let T := Algebra.adjoin K (Set.range (f ∘ x))
  let i := (f.comp S.val).codRestrict T (fun a => by
    unfold T
    rw [Set.range_comp,Algebra.adjoin_image]
    exact ⟨a.val,a.property,rfl⟩)
  exact Independent.algebraic_map i.toRingHom f.toRingHom
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) (fun _ => rfl) h

/-- Transport a rational algebraic label between independent parameter tuples. -/
theorem transport [Finite J] [IsAlgClosed F] (b : I → MvPolynomial J K)
    (x : J → L) (y : J → F) (f : L →ₐ[K] F)
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y)
    (p q : MvPolynomial J K)
    (h : IsAlgebraic (Algebra.adjoin K (Set.range (aeval x ∘ b))) (aeval x p / aeval x q)) :
    IsAlgebraic (Algebra.adjoin K (Set.range (aeval y ∘ b))) (aeval y p / aeval y q) := by
  have h0 := hx.map (f := f) f.injective.injOn
  obtain ⟨σ,hσ⟩ := ThreePlane.Moving.move_tuple_of_ker
    ((algebraicIndependent_iff_ker_eq_bot.mp h0).trans
      (algebraicIndependent_iff_ker_eq_bot.mp hy).symm)
  let u := σ.toAlgHom.comp f
  have e : y = u ∘ x := (funext hσ).symm
  have e' : aeval y ∘ b = u ∘ (aeval x ∘ b) := funext fun i => by
    rw [e]
    exact eval_comp x u (b i)
  rw [e',e,eval_comp,eval_comp,← map_div₀]
  exact algebraic_image _ u h

end Residual

end ThreePlane.Exchange
