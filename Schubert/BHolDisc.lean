module

public import Schubert.BHolDiscBranch
public import Schubert.BHolDiscSphere

@[expose] public section

/-! # Degree of the discriminant

The discriminant of a basis of sections separating all finite jets has
one simple zero per branch value, no other finite zeros or poles, and at
infinity a pole of twice the sum of the column degrees. The degree-zero
theorem on the base sphere gives the exact numerical identity.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology Set
open scoped Classical OnePoint
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ} (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

theorem discr_order (hf : ∀ j, f j ∈ C.sec (r j))
    (hl : LinearIndependent ℂ (fun j => C.lead (f j))) (hj : C.JetIndependent f)
    (z : OnePoint ℂ) :
    BVal.LocalOrderOff (fun w : OnePoint ℂ => w.elim 0 (C.discriminant f))
      (Sphere.exceptional C.D) z (Sphere.order C.D (2 * ∑ j, r j) z) := by
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨u,au,nu,hu⟩ := C.discr_infinity hf hl
    refine ⟨Sphere.recip,univ,isOpen_univ,mem_univ _,
      Sphere.embedding_recip.comp isOpen_univ.isOpenEmbedding_subtypeVal,
      Sphere.recip_zero,u,au,nu,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hu] with t ht good
    have nt : t ≠ 0 := by
      rintro rfl
      exact good (by simp [Sphere.exceptional])
    rw [Sphere.recip_of_ne nt,Sphere.order,ite_eq_left (rfl : (∞ : OnePoint ℂ) = ∞)]
    exact ht nt
  | coe b =>
    let A : ℂ → OnePoint ℂ := fun t => ↑(b+t)
    have a0 : A 0 = ↑b := by simp [A]
    have emb : IsOpenEmbedding A :=
      OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft b).isOpenEmbedding
    refine ⟨A,univ,isOpen_univ,mem_univ _,
      emb.comp isOpen_univ.isOpenEmbedding_subtypeVal,a0,?_⟩
    have ord : Sphere.order C.D (2 * ∑ j, r j) (↑b) =
        if b ∈ C.D then 1 else 0 := by
      simp [Sphere.order]
    rw [ord]
    by_cases hb : b ∈ C.D
    · obtain ⟨u,au,nu,hu⟩ := C.discr_branch hf hj hb
      refine ⟨u,au,nu,?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp hu] with t ht good
      have nt : t ≠ 0 := by
        rintro rfl
        rw [a0] at good
        exact good (.inr ⟨b,hb,rfl⟩)
      rw [ite_eq_left hb,zpow_one]
      exact ht nt
    obtain ⟨u,au,nu,hu⟩ := C.discr_regular hf hj hb
    refine ⟨u,au,nu,?_⟩
    filter_upwards [hu] with t ht _
    rw [ite_eq_right hb,zpow_zero,one_mul]
    exact ht

/-- The local hypotheses on a system of sections suffice. Compactness and
connectedness of the source are unnecessary, as the final degree computation
takes place on the base. -/
theorem disc (r : Fin d → ℕ) (f : Fin d → Y → ℂ) (hf : ∀ j, f j ∈ C.sec (r j))
    (hl : LinearIndependent ℂ (fun j => C.lead (f j))) (hj : C.JetIndependent f) :
    C.D.ncard = 2 * ∑ j, r j := by
  apply Sphere.count C.D C.finite_D
  exact BVal.degree_zero_off _ _ _ ((C.finite_D.image OnePoint.some).insert ∞)
    (C.discr_order hf hl hj)

end Schubert.BHol.Cover
