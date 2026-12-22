module

public import Mathlib.RingTheory.Invariant.Galois

@[expose] public section

/-! # Orbit separation for geometric points of an integral closure

In residue characteristic zero, equality of orbit sums of ring maps
implies equality of the orbits by linear independence of multiplicative
characters. Applying this to the invariant subring gives transitivity
in each geometric fiber, both over the base and over intermediate normal
domains. No assumption of simple ramification enters here.
-/

noncomputable section
namespace Schubert.Inertia

variable {Ω B : Type*} [Field Ω] [CharZero Ω] [CommRing B]

private theorem orbit_sum {ι : Type*} [Fintype ι] [One ι]
    (f g : ι → B →* Ω) (eq : ∀ x, ∑ i, f i x = ∑ i, g i x) :
    ∃ i, ∀ x, f 1 x = g i x := by
  classical
  have key : (∑ i, Finsupp.single (f i) (1 : Ω)) = ∑ i, Finsupp.single (g i) (1 : Ω) := by
    apply linearIndependent_monoidHom B Ω
    rw [map_sum,map_sum]
    simp only [Finsupp.linearCombination_single,one_smul]
    funext x
    rw [Finset.sum_apply,Finset.sum_apply]
    exact eq x
  have cnt := congrArg (fun w : (B →* Ω) →₀ Ω => w (f 1)) key
  simp only [sum_apply,Finsupp.single_apply,Finset.sum_boole,Nat.cast_inj] at cnt
  have pos : 0 < (Finset.univ.filter fun i => f 1 = g i).card := by
    rw [← cnt]
    exact Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  exact ⟨i,fun x => DFunLike.congr_fun (Finset.mem_filter.mp hi).2 x⟩

theorem orbit (A : Type*) [CommRing A] [Algebra A B]
    [Finite (B ≃ₐ[A] B)] [Algebra.IsInvariant A B (B ≃ₐ[A] B)]
    (f g : B →+* Ω) (he : ∀ x : A, f (algebraMap A B x) = g (algebraMap A B x)) :
    ∃ σ : B ≃ₐ[A] B, ∀ x, f x = g (σ x) := by
  classical
  let := Fintype.ofFinite (B ≃ₐ[A] B)
  let m (ψ : B →+* Ω) (σ : B ≃ₐ[A] B) : B →* Ω :=
    ψ.toMonoidHom.comp σ.toAlgHom.toRingHom.toMonoidHom
  apply orbit_sum (m f) (m g)
  intro x
  change ∑ σ : B ≃ₐ[A] B, f (σ x) = ∑ σ : B ≃ₐ[A] B, g (σ x)
  rw [← map_sum,← map_sum]
  obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A:=A) (G:=B ≃ₐ[A] B)
    (∑ σ : B ≃ₐ[A] B, σ x) (by
      intro t
      rw [AlgEquiv.smul_def,map_sum]
      exact Equiv.sum_comp (Equiv.mulLeft t) (fun σ : B ≃ₐ[A] B => σ x))
  rw [← ha,he]

end Schubert.Inertia
