module

public import ThreeGlobal.ExchangeLRProfilesLine

/-! Combining two separate zero-kernel witnesses in a common pencil. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Profiles

open Module Matrix Filter ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

theorem clear_smul {M : Motions ι n L} (h : clear M X) {t : L} (ht : t ≠ 0) :
    clear (t • M) X := by
  intro Z hz
  apply h
  have e : delta (arrows (t • M)) Z = t • delta (arrows M) Z := by
    funext b
    simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,deltaAt,mat,Pi.smul_apply,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  rw [e] at hz
  exact ((moves (single X)).smul_mem_iff ht).mp hz

theorem together [Fintype ι] [Infinite L] {M N : Motions ι n L}
    (mx : M ∈ moves (single X)) (my' : M ∈ moves (single Y))
    (nx : N ∈ moves (single X)) (ny : N ∈ moves (single Y))
    (cm : clear M X) (cn : clear N Y) :
    ∃ R : Motions ι n L, R ∈ moves (ThreePlane.Exchange.joint X Y) ∧ clear R X ∧ clear R Y := by
  have a := pencil_clear cm nx
  have b := inv_injective.tendsto_cofinite.eventually (pencil_clear cn my')
  obtain ⟨t,⟨ht,h⟩,ne⟩ := ((a.and b).and (eventually_cofinite_ne 0)).exists
  refine ⟨_,?_,ht,?_⟩
  · intro j _
    exact ⟨((moves (single X)).add_mem nx ((moves (single X)).smul_mem t mx)) j (Set.mem_univ _),
      ((moves (single Y)).add_mem ny ((moves (single Y)).smul_mem t my')) j (Set.mem_univ _)⟩
  simpa only [smul_add,smul_inv_smul₀ ne,add_comm] using clear_smul h ne

theorem meeting_motion [Fintype ι] {M : Motions ι n L} (cx : clear M X) (cy : clear M Y)
    (he : excess (ThreePlane.Exchange.joint X Y) = 0) :
    ∀ N : Motions ι n L, ∃ Z, N - delta (arrows M) Z ∈ moves (ThreePlane.Exchange.joint X Y) := by
  let C := ThreePlane.Exchange.joint X Y
  let f := (moves C).mkQ.comp (delta (arrows M))
  have ke : f.ker ≤ guards C := by
    intro z hz
    have d : delta (arrows M) z ∈ moves C := (Submodule.Quotient.mk_eq_zero _).mp hz
    have p := cx z (fun b t => (d b t).1)
    have q := cy z (fun b t => (d b t).2)
    exact fun v t => ⟨p v t,q v t⟩
  have e : ((finrank L (Changes ι n L) : ℤ) - finrank L (guards C)) =
      (finrank L (Motions ι n L) : ℤ) - finrank L (moves C) := by
    rw [guards,moves,pi_codimension,pi_codimension]
    simp only [coRank_eq]
    exact sub_eq_zero.mp he
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have := f.finrank_range_add_finrank_ker
    have := Submodule.finrank_mono ke
    have := (moves C).finrank_quotient_add_finrank
    have := f.range.finrank_le
    omega
  intro N
  obtain ⟨Z,hz⟩ := surj ((moves C).mkQ N)
  exact ⟨Z,(Submodule.Quotient.eq _).mp hz.symm⟩

end ThreePlane.Compute.LR.Profiles
