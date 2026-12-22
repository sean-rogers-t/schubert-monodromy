module

public import Schubert.BDiffPolyBasic

@[expose] public section

/-!
# Trace polynomials and their dimension

The growth condition in height n gives exactly n−1 coefficients, with
natural subtraction so that heights zero and one both give zero.
The leading vectors of a least tuple account for the one-dimensional
space of constant sections.
-/

noncomputable section
namespace Schubert.BHol
open Module

theorem poly_subsingleton {n : ℕ} (small : n ≤ 1) : Subsingleton (poly n) :=
  ⟨fun f g => Subtype.ext ((poly_eq_zero small f).trans (poly_eq_zero small g).symm)⟩

/-- Polynomial evaluation as a linear equivalence. -/
def polyEquiv : (n : ℕ) → (Fin (n-1) → ℂ) ≃ₗ[ℂ] poly n
  | 0 =>
    letI := poly_subsingleton (n:=0) (by decide)
    LinearEquiv.ofSubsingleton (Fin 0 → ℂ) _
  | 1 =>
    letI := poly_subsingleton (n:=1) (by decide)
    LinearEquiv.ofSubsingleton (Fin 0 → ℂ) _
  | n+2 =>
    (Fin.consLinearEquiv ℂ (fun _ : Fin (n+1) => ℂ)).symm.trans
      (((LinearEquiv.refl ℂ ℂ).prodCongr (polyEquiv (n+1))).trans (polyStep n))

theorem polyEquiv_apply (n : ℕ) (a : Fin (n-1) → ℂ) (z : ℂ) :
    (polyEquiv n a).val z = ∑ i, a i * z ^ i.val := by
  induction n with
  | zero =>
    rw [poly_eq_zero (by decide : 0 ≤ 1)]
    simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [poly_eq_zero (by decide : 1 ≤ 1)]
      simp
    | succ n =>
      rw [polyEquiv]
      change a (0 : Fin (n+1)) + z * (polyEquiv (n+1) (fun i : Fin n => a i.succ)).val z =
        ∑ i : Fin (n+1), a i * z ^ i.val
      rw [ih,Finset.mul_sum,Fin.sum_univ_succ (fun i : Fin (n+1) => a i * z ^ i.val),
        Fin.val_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ,pow_succ]
      ring

theorem poly_iff (n : ℕ) (f : ℂ → ℂ) :
    f ∈ poly n ↔ ∃! a : Fin (n-1) → ℂ, ∀ z, f z = ∑ i, a i * z ^ i.val := by
  simp_rw [← polyEquiv_apply]
  constructor
  · intro hf
    obtain ⟨a,ha⟩ := (polyEquiv n).surjective ⟨f,hf⟩
    refine ⟨a,fun z => by rw [ha],fun b hb => (polyEquiv n).injective ?_⟩
    rw [ha]
    exact Subtype.ext (funext fun z => (hb z).symm)
  rintro ⟨a,ha,_⟩
  rw [funext ha]
  exact (polyEquiv n a).property

theorem poly_finite (n : ℕ) : FiniteDimensional ℂ (poly n) :=
  FiniteDimensional.of_surjective (polyEquiv n).toLinearMap (polyEquiv n).surjective

theorem poly_dim (n : ℕ) : finrank ℂ (poly n) = n-1 := by
  rw [← (polyEquiv n).finrank_eq,finrank_pi,Fintype.card_fin]

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} [CompactSpace Y] [ConnectedSpace Y]

theorem sec_zero_dim (C : Cover Y d) : finrank ℂ (C.sec 0) = 1 := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Y)
  let e : C.sec 0 ≃ₗ[ℂ] ℂ := {
    toFun f := f.val z
    invFun a := ⟨fun _ => a,by
      refine ⟨fun _ _ => analyticAt_const,fun _ _ => ?_⟩
      simp only [pow_zero,one_mul,ite_self]
      exact analyticAt_const⟩
    left_inv f := Subtype.ext (funext fun w => C.constant f z w)
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  rw [e.finrank_eq,finrank_self]

theorem Least.poly_dim {C : Cover Y d} {r : Fin d → ℕ} {f : Fin d → Y → ℂ}
    (l : C.Least r f) :
    finrank ℂ (∀ i, poly (r i)) + d = (∑ i, r i) + 1 := by
  let : ∀ i, FiniteDimensional ℂ (poly (r i)) := fun i => poly_finite _
  have zero := l.dimension 0
  rw [C.sec_zero_dim] at zero
  rw [finrank_pi_fintype]
  simp_rw [BHol.poly_dim]
  calc
    _ = ∑ i, (r i - 1 + 1) := by simp [Finset.sum_add_distrib]
    _ = ∑ i, (r i + (0+1 - r i)) := Finset.sum_congr rfl fun i _ => by omega
    _ = _ := by rw [Finset.sum_add_distrib,← zero]

end Cover
end Schubert.BHol

