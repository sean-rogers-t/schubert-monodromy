module

public import ThreeGlobal.RealizeSquareClass
public import ThreeGlobal.RealizeIndependence

/-!
# Quadratic generators and products of characters

A product relation among signs makes the product of their square roots
fixed. If the individual square classes are independent, every sign in
the relation is therefore trivial.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Finset

variable {F L G P I : Type} [Field F] [Field L] [Algebra F L] [Group G] [Group P]
  {u : G →* (L ≃ₐ[F] L)} {f : G →* P} {χ : P →* ℤˣ} {x : F}

def scalarSign (L : Type) [Field L] : ℤˣ →* L :=
  (Int.castRingHom L).toMonoidHom.comp (Units.coeHom ℤ)

theorem scalarSign_inj [CharZero L] : Function.Injective (scalarSign L) :=
  fun _ _ h => Units.ext (Int.cast_injective (α := L) h)

/-- A radical realizing a character in a common extension. -/
def Radical (u : G →* (L ≃ₐ[F] L)) (f : G →* P) (χ : P →* ℤˣ) (x : F) : Prop :=
  ∃ z : L, z ≠ 0 ∧ algebraMap F L x = z^2 ∧ ∀ g, u g z = scalarSign L (χ (f g)) * z

theorem Radical.nonzero (r : Radical u f χ x) : x ≠ 0 := by
  obtain ⟨z,ne,eq,_⟩ := r
  intro zero
  exact pow_ne_zero 2 ne (eq.symm.trans (by rw [zero,map_zero]))

theorem Radical.trivial [CharZero L] (r : Radical u f χ x) (onto : Function.Surjective f)
    (sq : IsSquare x) (p : P) : χ p = 1 := by
  obtain ⟨z,ne,eq,move⟩ := r
  obtain ⟨a,rfl⟩ := sq.exists_sq
  obtain ⟨g,rfl⟩ := onto p
  rw [map_pow] at eq
  have fixed : u g z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with same|other
    · rw [same,AlgEquiv.commutes]
    rw [other,map_neg,AlgEquiv.commutes]
  apply scalarSign_inj (L := L)
  apply mul_right_cancel₀ ne
  rw [← move,fixed,map_one,one_mul]

theorem sign_split [Fintype I] [DecidableEq I] (v : I → P) (χ : (I → P) →* ℤˣ) :
    χ v = ∏ i, χ (MonoidHom.mulSingle (fun _ => P) i (v i)) := by
  have aux (s : Finset I) :
      χ (fun j => if j ∈ s then v j else 1) =
      ∏ i ∈ s, χ (MonoidHom.mulSingle (fun _ => P) i (v i)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun j => if j ∈ (∅ : Finset I) then v j else 1) = 1 by funext i; simp]
      rw [map_one,prod_empty]
    | @insert i s off ih =>
      rw [prod_insert off,← ih,← map_mul]
      apply congrArg χ
      funext j
      change (if j ∈ insert i s then v j else 1) =
        (Pi.mulSingle i (v i) : I → P) j * (if j ∈ s then v j else 1)
      by_cases ji : j = i
      · simp [ji,off]
      simp [ji]
  simpa using aux univ

theorem radical_product [Fintype I] {f : I → G →* P} {χ : I → P →* ℤˣ} {x : I → F}
    (base : ∀ z, (∀ g, u g z = z) → ∃ a, algebraMap F L a = z)
    (rad : ∀ i, Radical u (f i) (χ i) (x i))
    (eq : ∀ g, ∏ i, χ i (f i g) = 1) : IsSquare (∏ i, x i) := by
  choose z hz hs hm using rad
  have fixed (g : G) : u g (∏ i, z i) = ∏ i, z i := by
    rw [map_prod]
    simp_rw [fun i => hm i g]
    rw [prod_mul_distrib,← map_prod,eq,map_one,one_mul]
  obtain ⟨a,ha⟩ := base _ fixed
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨a,?_⟩
  apply (algebraMap F L).injective
  rw [map_prod,map_pow,ha]
  simp_rw [hs]
  rw [prod_pow]

end ThreePlane.Exchange.Realize
