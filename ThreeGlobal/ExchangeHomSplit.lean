module

public import ThreeGlobal.ExchangeHomUnique

/-!
# Splitting a subquotient

For I ≤ H ≤ R, correct arbitrary vertex projections onto H by solving
the differential for R/H → H/I. The corrected projections commute
modulo I. Their kernels in R/I give the required complement.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ} {ar : ι → Arrows n L}
    {H I R : Packet ι n L}

/-- Surjectivity permits a splitting of R/I over its quotient R/H. -/
theorem split_exists (hi : preserved ar I) (hh : preserved ar H) (hr : preserved ar R)
    (ih : I ≤ H) (hr' : H ≤ R) (hs : Solves ar H R I H) :
    ∃ T : Packet ι n L, preserved ar T ∧ H ⊓ T = I ∧ H ⊔ T = R := by
  obtain ⟨P,hP,_,hp⟩ := vertex_projections H ⊤
  rw [sup_top_eq] at hp
  have ph : ∀ b, deltaAt ar P b ∈ stable (H (armSource b)) (I (armTarget b)) := by
    intro b x hx
    rw [deltaAt, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hP _ _ (hh b x hx), hP _ _ hx, sub_self]
    exact Submodule.zero_mem _
  have pr : ∀ v, P v ∈ stable (R v) (H v) := fun v x _ => hp v x Submodule.mem_top
  obtain ⟨X,xh,xr,hx⟩ := hs (delta ar P) ph (preserves_change hr hh P pr)
  let Q := P - X
  have qr : ∀ v, Q v ∈ stable (R v) (H v) :=
    fun v => Submodule.sub_mem _ (pr v) (xr v)
  have qh (v) (x) (h : x ∈ H v) : x - Q v *ᵥ x ∈ I v := by
    unfold Q
    rw [Pi.sub_apply, sub_mulVec, hP v x h, sub_sub_cancel]
    exact xh v x h
  have dq (b : ArmArrow ι n) :
      deltaAt ar Q b ∈ stable (R (armSource b)) (I (armTarget b)) := by
    change delta ar (P - X) b ∈ _
    rw [map_sub, Pi.sub_apply]
    exact hx b
  let T : Packet ι n L := fun v => R v ⊓ (I v).comap (Q v).mulVecLin
  refine ⟨T,?_,?_,?_⟩
  · intro b x h
    refine ⟨hr b x h.1,?_⟩
    have e := (I _).add_mem (dq b x h.1) (hi b _ h.2)
    rw [deltaAt, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVecLin_apply,
      sub_add_cancel] at e
    exact e
  · apply le_antisymm
    · intro v x h
      have e := (I v).add_mem (qh v x h.1) h.2.2
      rwa [mulVecLin_apply, sub_add_cancel] at e
    intro v x h
    refine ⟨ih v h,hr' v (ih v h),?_⟩
    have e := (I v).sub_mem h (qh v x (ih v h))
    rw [sub_sub_cancel] at e
    exact e
  apply le_antisymm (sup_le hr' (fun _ => inf_le_left))
  intro v x h
  have hy := qr v x h
  refine Submodule.mem_sup.mpr ⟨_,hy,x - Q v *ᵥ x,⟨(R v).sub_mem h (hr' v hy),?_⟩,
    add_sub_cancel _ _⟩
  change Q v *ᵥ (x - Q v *ᵥ x) ∈ I v
  rw [mulVec_sub]
  exact qh v _ hy

/-- The splitting is unique when the homogeneous differential also
has zero kernel. -/
theorem split_unique (hi : preserved ar I) (hh : preserved ar H) (hr : preserved ar R)
    (ih : I ≤ H) (hr' : H ≤ R) (hz : HomZero ar H R I H) (hs : Solves ar H R I H) :
    ∃! T : Packet ι n L, preserved ar T ∧ H ⊓ T = I ∧ H ⊔ T = R := by
  obtain ⟨T,ht,ti,tr⟩ := split_exists hi hh hr ih hr' hs
  exact ⟨T,⟨ht,ti,tr⟩,fun _ hv => split_subsingleton hh ht hv.1 hz ti tr hv.2.1 hv.2.2⟩

end ThreePlane.Exchange
