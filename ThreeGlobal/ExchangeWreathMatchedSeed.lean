module

public import ThreeGlobal.ExchangeWreathMatchedColors

/-!
# A signed generator supplies the matched swaps

The matchings are read in the charts produced by the synchronization
theorem. Each needed transposition is a conjugate of the given element.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q Ω I Y D : Type} [Group G] [Group Q] [LinearOrder D]
  [Fintype Y] [DecidableEq Y] [Nontrivial Y] {π : G →* Perm Ω} {q : Q →* Perm I}
  {d : Ω → Ω → D} {f : Ω → I} {c : ∀ i, {x // f x = i} ≃ Y} {g : G}

omit [Fintype Y] [DecidableEq Y] [Nontrivial Y] in
theorem rechart_symm (e : Ω ≃ I × Y) (t : I → Perm Y) (i : I) (x : Y) :
    (rechart e t).symm (i,t i x) = e.symm (i,x) := by
  change e.symm (i,(t i).symm (t i x)) = _
  rw [(t i).symm_apply_apply]

theorem Signed.matched_swaps (seed : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {z : Ω} (hz : π g z ≠ z)
    (s : Swaps π (coordinates f c) (matrix c d)) :
    MatchedSwaps π (rechart (coordinates f c) s.chart) s.classes d
      (Set.range fun h : G => h*g*h⁻¹) := by
  intro i k r _
  obtain ⟨a,b,ab⟩ := exists_pair_ne Y
  obtain ⟨h,u,v⟩ := orb z (π g z) (point c i a) (point c i b)
    (seed.vertical z).symm hz.symm ((point_in c i a).trans (point_in c i b).symm)
    ((point_inj c i).ne ab)
  have mv : π (h*g*h⁻¹) (point c i a) = point c i b := by
    rw [← u,conjugate_apply,v]
  have signed := seed.conjugate dist pr h
  obtain ⟨σ,vg⟩ := signed.vertical_action c
  have supp := s.support ab vg (signed.pattern dist orb vg ab mv)
  refine ⟨_,⟨h,rfl⟩,_,_,(s.chart i).injective.ne ab,supp.1 i (s.classes.refl i),supp.1 k r,?_⟩
  change Varies (matrix c d i k) at r
  have right : (rechart (coordinates f c) s.chart).symm (k,s.chart i a) =
      point c k (s.matching r a) := by
    rw [← s.chart_relation r,rechart_symm]
    rfl
  rw [right,rechart_symm,rechart_symm]
  exact s.matched r a b ab.symm

end ThreePlane.Exchange.Wreath
