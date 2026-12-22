module

public import Schubert.FiberDescent

@[expose] public section

/-!
# Removing pairs with distinct critical points near a generic value

Work inside the scheme-theoretic fiber product. Merely comparing the
two topological projections would lose pairs of distinct geometric
points lying above the same scheme point.
-/

noncomputable section
namespace Schubert.Spread
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem extract {T : Type*} [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T]
    {C U : Set T} (hc : IsClosed C) (hu : IsOpen U)
    {x : T} (h : x ∈ closure (C ∩ U)) : ∃ y ∈ C ∩ U, y ⤳ x := by
  obtain ⟨S,hS,cl,irr,eq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let S' := {s ∈ S | (s ∩ U).Nonempty}
  have c : IsClosed (⋃₀ S') := (hS.subset (show S' ⊆ S from fun _ e => e.1)).isClosed_sUnion
    (fun _ e => cl _ e.1)
  have sub : C ∩ U ⊆ ⋃₀ S' := by
    rw [eq]
    rintro x ⟨⟨s,hs,hx⟩,hu⟩
    exact ⟨s,⟨hs,x,hx,hu⟩,hx⟩
  obtain ⟨s,⟨hs,ne⟩,hx⟩ := closure_minimal sub c h
  have g := (irr s hs).isGenericPoint_genericPoint (cl s hs)
  exact ⟨_,⟨eq.symm ▸ Set.mem_sUnion_of_mem g.mem hs,(g.mem_open_set_iff hu).mpr ne⟩,
    g.specializes hx⟩

variable {X Y : Scheme.{u}}

theorem local_extract [IsLocallyNoetherian X]
    {C U : Set X} (hc : IsClosed C) (hu : IsOpen U)
    {x : X} (h : x ∈ closure (C ∩ U)) : ∃ y ∈ C ∩ U, y ⤳ x := by
  obtain ⟨A,j,hj,⟨w,rfl⟩,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x) (U := ⊤) trivial
  have := isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  have hjw : w ∈ closure (j ⁻¹' (C ∩ U)) :=
    j.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage h
  rw [Set.preimage_inter] at hjw
  obtain ⟨y,hy,sp⟩ := extract (hc.preimage j.continuous) (hu.preimage j.continuous) hjw
  exact ⟨j y,hy,sp.map j.continuous⟩

/-- Excluding a locally closed set at the generic point suffices when
every bad point maps into the closure of this generic point. -/
theorem remove (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian X]
    {C U : Set X} (hc : IsClosed C) (hu : IsOpen U) (b : Y)
    (h : ∀ x ∈ C ∩ U, b ⤳ f x) (none : ∀ x ∈ C ∩ U, f x ≠ b) :
    ∃ V : Y.Opens, b ∈ V ∧ ∀ x ∈ C ∩ U, f x ∉ V := by
  refine ⟨⟨(f '' closure (C ∩ U))ᶜ,(f.isClosedMap _ isClosed_closure).isOpen_compl⟩,
    ?_,fun x hx hv => hv ⟨x,subset_closure hx,rfl⟩⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hs⟩ := local_extract hc hu hx
  exact none y hy ((hs.map f.continuous).antisymm (h y hy)).eq

end Schubert.Spread
