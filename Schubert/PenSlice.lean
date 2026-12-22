module

public import Schubert.PenFixed
public import Schubert.PenSlicePath

@[expose] public section

/-! # The Grassmannian of the moving input

A pencil sits inside this larger family with exactly the same fibers.
Hence the larger base also realizes every permutation. The connectedness
argument for the larger base only moves the chosen plane.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember PenZariski Global FrameMap Analytic Divisorial PenMotion
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- All transverse configurations with the prescribed stationary planes. -/
def slice (F : Fixed α β a i) : Set (Locus α β a) :=
  {B | ∀ j : {j // j ≠ i}, (B.val j.val).toSubmodule = F.val j}

abbrev sliceCover (F : Fixed α β a i) :=
  (slice F).restrictPreimage (project α β a)

def sliceSheets (F : Fixed α β a i) (b : slice F) :
    (sliceCover F ⁻¹' {b}) ≃ Solutions (Fintype.card α) (underlying b.val.val) :=
  (fiberEquiv _ _ b).trans (solutions b.val)

def SliceFull (F : Fixed α β a i) (d : ℕ) : Prop :=
  PathConnectedSpace ↥(slice F) ∧
  ∃ c : IsCoveringMap (sliceCover F), ∀ b : slice F,
    Finite (Solutions (Fintype.card α) (underlying b.val.val)) ∧
    Nat.card (Solutions (Fintype.card α) (underlying b.val.val)) = d ∧
    Function.Surjective (c.monodromyPerm b) ∧
    Function.Surjective ((sliceSheets F b).permCongrHom.toMonoidHom.comp (c.monodromyPerm b))

variable [Fintype ι] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem enlarge (P : Flag ℂ α β a i) (h : Symmetric P (sheetCount ℂ α β a hk)) :
    SliceFull (stationary P) (sheetCount ℂ α β a hk) := by
  obtain ⟨pc,cov,all⟩ := h
  obtain ⟨b⟩ := pc.nonempty
  let F := stationary P
  have sub : domain P ⊆ slice F := fun _ hb => hb.2.2
  let g := Set.inclusion sub
  let f := Set.inclusion (Set.preimage_mono (f:=project α β a) sub)
  let c := (transverseCover hk hm cap total).restrictPreimage (slice F)
  let e := (fiberEquiv (project α β a) (domain P) b).trans
    (fiberEquiv (project α β a) (slice F) (g b)).symm
  have sur := full_transfer cov c f g (continuous_inclusion _) (continuous_inclusion _)
    (fun _ => rfl) b e (fun _ => rfl) (all b).2.2.1
  have pc' : PathConnectedSpace ↥(slice F) := ⟨⟨g b⟩,slice_joined hk cap total P⟩
  refine ⟨pc',c,fun u => ?_⟩
  obtain ⟨δ⟩ := pc'.joined (g b) u
  have full := full_along_path c δ sur
  exact ⟨(number hk hm cap total u.val).1,(number hk hm cap total u.val).2,full,
    (sliceSheets F u).permCongrHom.surjective.comp full⟩

include hk hm pos cap total in
/-- For a general tuple of the other inputs, moving just the chosen input
in its Grassmannian gives the full symmetric group at every transverse base point. -/
theorem one_plane (i : ι) :
    ∃ U : Set (Fixed α β a i), U.Nonempty ∧ FixedOpen U ∧
      (∀ V, FixedOpen V → V.Nonempty → (U ∩ V).Nonempty) ∧
      ∀ F ∈ U, SliceFull F (sheetCount ℂ α β a hk) := by
  obtain ⟨S,ns,op,ok⟩ := symmetric hk hm cap total pos i
  refine ⟨stationary '' S,ns.image _,stationary_open ((openFlags_iff _).mp op),?_,?_⟩
  · rintro V hv ⟨F,hF⟩
    let P := ns.choose
    let Q : Flag ℂ α β a i := {P with fixed := F.val, dim_fixed := F.property}
    obtain ⟨R,r,s⟩ := opens_meet ℂ hk pos cap op ((openFlags_iff _).mpr hv.preimage) ns ⟨Q,hF⟩
    exact ⟨_,⟨R,r,rfl⟩,s⟩
  · rintro _ ⟨P,hP,rfl⟩
    exact enlarge hk hm cap total P (ok P hP)

end Schubert.OneInput
