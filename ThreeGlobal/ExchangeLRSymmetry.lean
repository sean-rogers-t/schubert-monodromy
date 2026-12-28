module

public import ThreeGlobal.ExchangeLRProductBranch

/-!
# Detect the full symmetric image from the number of orbitals

The converse to double transitivity here uses the Grassmannian tower
theorem. Double transitivity alone is insufficient for general actions.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Orbit

open Equiv ThreePlane.Cover ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Place ThreePlane.Duality

private theorem twice_of_onto {G Ω : Type*} [Group G] {π : G →* Perm Ω}
    (h : Function.Surjective π) : Twice π := by
  classical
  intro a b c d ab cd
  let u := swap a c
  have au : u a = c := swap_apply_left a c
  have ne : c ≠ u b := au ▸ (show u a ≠ u b from u.injective.ne ab)
  obtain ⟨g,hg⟩ := h (swap (u b) d * u)
  exact ⟨g,by rw [hg,Perm.mul_apply,au,swap_apply_of_ne_of_ne ne cd],
    by rw [hg,Perm.mul_apply,swap_apply_left]⟩

private theorem transfer {G H Ω Ψ : Type*} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {e : Ω ≃ Ψ}
    (h : SameAction π ρ e) (s : Function.Surjective π) : Function.Surjective ρ := by
  intro u
  obtain ⟨g,hg⟩ := s ((e.trans u).trans e.symm)
  obtain ⟨v,hv⟩ := h.forward g
  refine ⟨v,Perm.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← hv,hg]
  simp

private theorem onto_of_order {G Ω : Type} [Group G] [Finite Ω] {π : G →* Perm Ω}
    (h : imageOrder π = (Nat.card Ω).factorial) : Function.Surjective π := by
  classical
  let := Fintype.ofFinite Ω
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  change imageOrder π = Nat.card (Perm Ω)
  rw [h,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm]

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {k m n : ℕ}
    {p : ι → Fin k → ℕ} (K : Type) [Field K] [CharZero K] (s : Shape p n m)

theorem symmetric_iff :
    (Jacobian.values s).card ≤ 2 ↔ Function.Surjective (geometricAction K n m p) := by
  have test : (Jacobian.values s).card ≤ 2 ↔ Twice (geometricAction K n m p) := by
    rw [← Jacobian.twice_iff K s,Jacobian.twice,decide_eq_true_eq]
  refine ⟨fun h => ?_,fun h => test.mpr (twice_of_onto h)⟩
  have fin := (geometric_cell_finite K s).1
  by_cases pos : 0 < genericDegree K n m p
  · obtain ⟨xs,g,_,_⟩ := arithmetic_of_shape s pos
    rw [Jacobian.values_card,g.central_count s] at h
    have fits : Certificate.Fits (towerDegree xs) (offDiagonal xs) xs :=
      ⟨g.parameters,rfl,rfl⟩
    apply onto_of_order
    rw [g.order,g.degree]
    rcases show offDiagonal xs = 0 ∨ offDiagonal xs = 1 by omega with e|e
    · rw [e] at fits
      obtain ⟨_,rfl⟩ := Certificate.fits_zero.mp fits
      simp [towerOrder,towerDegree]
    rw [e] at fits
    have eq := (Certificate.fits_one.mp fits).2
    generalize towerDegree xs = d at eq
    subst xs
    simp [towerOrder,towerDegree]
  intro u
  refine ⟨1,Perm.ext fun x => ?_⟩
  exact (pos (Nat.card_pos_iff.mpr ⟨⟨x⟩,fin⟩)).elim

theorem incidence_iff :
    (Jacobian.values s).card ≤ 2 ↔ Function.Surjective (incidenceAction K n m p) := by
  have a : SameAction (incidenceAction K n m p) (geometricAction K n m p)
      (fieldLifts (generic_rows K n m p) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K p s.size)
  rw [symmetric_iff K]
  exact ⟨transfer a.symm,transfer a⟩

end ThreePlane.Compute.LR.Orbit
