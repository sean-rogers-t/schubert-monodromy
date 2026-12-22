module

public import Schubert.EqualityIdeal
public import Schubert.DescendPlane
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! # Finitely many coefficients suffice for a marked family

Extend all the planes from a common finitely generated subring. The
containment equations vanish already over that subring by injectivity.
-/

noncomputable section
namespace Schubert.Global
open Descent

variable {α β ι R : Type*} [CommRing R] [Fintype α] [Fintype β] {c : ι → ℕ}

theorem restrict_le {m n : ℕ} (S : Subring R) (M : Plane S α β m) (N : Plane S α β n)
    (h : (mapPlane S.subtype M).toSubmodule ≤ (mapPlane S.subtype N).toSubmodule) :
    M.toSubmodule ≤ N.toSubmodule := by
  have he := (containmentIdeal_iff M N S.subtype).mpr h
  have hz : containmentIdeal M N ≤ RingHom.ker (RingHom.id S) := by
    intro x hx
    exact Subtype.ext (he hx)
  simpa only [mapPlane_id] using (containmentIdeal_iff _ _ _).mp hz

theorem total_descend [Finite ι] (R : Type*) [CommRing R]
    (p : Total R α β c) :
    ∃ S : Subring R, Algebra.FiniteType ℤ S ∧
      ∃ q : Total S α β c, mapTotal S.subtype q = p := by
  obtain ⟨t,ft,ht⟩ := plane_descend p.2.1
  choose b fb hb using fun i => plane_descend (p.1 i)
  choose l fl hl using fun i => plane_descend (p.2.2 i).val
  let u : Set R := t ∪ (⋃ i, b i) ∪ (⋃ i, l i)
  have fu : u.Finite := (ft.union (Set.finite_iUnion fb)).union (Set.finite_iUnion fl)
  let S := (Algebra.adjoin ℤ u).toSubring
  have mem : u ⊆ S := Algebra.subset_adjoin
  obtain ⟨H,eH⟩ := ht S (fun x hx => mem (.inl (.inl hx)))
  choose B eB using fun i => hb i S (fun x hx => mem (.inl (.inr (Set.mem_iUnion.mpr ⟨i,hx⟩))))
  choose L eL using fun i => hl i S (fun x hx => mem (.inr (Set.mem_iUnion.mpr ⟨i,hx⟩)))
  have le (i : ι) : (L i).toSubmodule ≤ H.toSubmodule ⊓ (B i).toSubmodule := by
    apply le_inf
    · apply restrict_le
      rw [eL,eH]
      exact (p.2.2 i).property.trans inf_le_left
    · apply restrict_le
      rw [eL,eB]
      exact (p.2.2 i).property.trans inf_le_right
  refine ⟨S,?_,⟨B,H,fun i => ⟨L i, le i⟩⟩,total_ext (funext eB) eH eL⟩
  exact Algebra.FiniteType.adjoin_of_finite (R:=ℤ) fu

end Schubert.Global
