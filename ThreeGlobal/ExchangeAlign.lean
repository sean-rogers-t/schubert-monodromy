module

public import ThreeGlobal.ExchangeAlignBase

/-!
# Comparison with independently chosen marks

A common inertia element acts at both ranks. Only two packets and
their two marks are required. The sum and intersection ranks give
a useful sufficient condition for each mark to distinguish its end.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r t b : VectorZ ι n} {ar : ι → Arrows n L} {f : fixing K ar}

/-- A bound at the central vertex suffices to distinguish a marked end. -/
theorem Fiber.apart_of_offset {X C : Fiber ar r} {U : Fiber ar t}
    (offset : rk (X.val ⊔ U.val) - rk (X.val ⊓ U.val) = b) (far : b none < dist₀ X C) :
    ¬ rk (X.val ⊔ U.val) ≥ rk (C.val ⊔ U.val) := by
  intro ge
  have up := shift_triangle X.val U.val C.val none
  have e := congrFun offset none
  specialize ge none
  rw [rk_sup,C.property.2,rk_sup,X.property.2,inf_comm C.val] at ge
  rw [rk_sup,X.property.2] at e
  apply far.not_ge
  simp only [dist₀,shift,X.property.2,Pi.add_apply,Pi.sub_apply] at up ge e ⊢
  omega

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.compare_marks (p : Problem K ar r) (q : Problem K ar t)
    (hf : f ∈ arrowInertia K ar) {X Y : Fiber ar r} {U V : Fiber ar t}
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (mu : action K ar t f U ≠ U) (mv : action K ar t f V ≠ V)
    (ap : ¬ rk (X.val ⊔ U.val) ≥ rk ((action K ar r f X).val ⊔ U.val))
    (bp : ¬ rk (Y.val ⊔ V.val) ≥ rk ((action K ar r f Y).val ⊔ V.val))
    (lt : dist₀ U V < dist₀ U (action K ar t f V)) :
    dist₀ X Y < dist₀ X (action K ar r f Y) := by
  have iv := (p.inertia_signed hf).involutive
  have it := (q.inertia_signed hf).involutive
  obtain ⟨σ,hs,rfl⟩ := hf
  obtain ⟨T,_,_,_,_,E,_,_,j,w,x,hj,_,hc,ex,ht,lift⟩ := Branch.model hs
  obtain ⟨F,_,_,_,i,h,_⟩ := Branch.common_overfield K L E
  let ρ := h.comp w
  have : IsLocalHom ρ := by
    constructor
    intro z hz
    apply (isUnit_map_iff w z).mp
    exact isUnit_iff_ne_zero.mpr (fun e => hz.ne_zero ((congrArg h e).trans (map_zero h)))
  let a := unpack (ρ ∘ x)
  have ey : ρ ∘ x = entries a := (entries_unpack _).symm
  have ht' : (entryIdeal K (entries a)).height = 1 := by
    rw [← ey,show ρ ∘ x = h ∘ (w ∘ x) from rfl,entryIdeal_map,ht]
  choose l hl el using lift 1
  let g := restrictToArrows K ar σ
  have hl' (z) : j (l z) = g.val (j z) := by
    have e := hl z
    rw [pow_one] at e
    exact e
  have el' (z) : ρ (l z) = ρ z := congrArg h (el z)
  obtain ⟨d⟩ := Duo.exists_duo p X j hj ρ hc l hl' el'
  obtain ⟨e⟩ := Duo.exists_duo p Y j hj ρ hc l hl' el'
  obtain ⟨u⟩ := Duo.exists_duo q U j hj ρ hc l hl' el'
  obtain ⟨v⟩ := Duo.exists_duo q V j hj ρ hc l hl' el'
  exact d.compare_aligned e u v p q hj hc i x ex ey ht' iv it mx my mu mv ap bp lt

theorem Problem.compare_marks_of_offset (p : Problem K ar r) (q : Problem K ar t)
    (hf : f ∈ arrowInertia K ar) {X Y : Fiber ar r} {U V : Fiber ar t}
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (mu : action K ar t f U ≠ U) (mv : action K ar t f V ≠ V)
    (ax : rk (X.val ⊔ U.val) - rk (X.val ⊓ U.val) = b)
    (ay : rk (Y.val ⊔ V.val) - rk (Y.val ⊓ V.val) = b)
    (lx : b none < dist₀ X (action K ar r f X))
    (ly : b none < dist₀ Y (action K ar r f Y))
    (lt : dist₀ U V < dist₀ U (action K ar t f V)) :
    dist₀ X Y < dist₀ X (action K ar r f Y) :=
  p.compare_marks q hf mx my mu mv (Fiber.apart_of_offset ax lx)
    (Fiber.apart_of_offset ay ly) lt

end ThreePlane.Exchange
