module

public import ThreeGlobal.ExchangeConnected
public import ThreeGlobal.ExchangeCount

/-!
# The only connected imprimitive case is a middle subset action
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open ThreePlane.Blocks ThreePlane.Cover ThreePlane.Place ThreePlane.Bridge ThreePlane.Frame
open Equiv Letters Wreath ThreePlane.Duality

theorem full_subset {G Ω L : Type} [Group G] [Fintype L] {π : G →* Perm Ω} {r : ℕ}
    (lo : 1 ≤ r) (hi : 2*r ≤ Fintype.card L) {f : Ω ≃ Subsets L r}
    (hf : SameAction π (subsetAction L r) f) : Full π := by
  let q := MonoidHom.id (Perm Unit)
  have base : Full q := .point ⟨(),fun _ => rfl⟩
  let c : Ω ≃ Unit × Subsets L r := f.trans (Equiv.punitProd _).symm
  apply Full.layer base lo hi (c := c)
  constructor
  · intro g
    obtain ⟨p,hp⟩ := hf.forward g
    refine ⟨1,fun _ => p,constant_bot _,fun i y => ?_⟩
    change ((),f (π g (f.symm y))) = _
    rw [hp,f.apply_symm_apply]
  intro δ σ _
  obtain ⟨g,hg⟩ := hf.backward (σ ())
  refine ⟨g,fun i y => ?_⟩
  change ((),f (π g (f.symm y))) = _
  rw [hg,f.apply_symm_apply]


variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} {s : Shape a n m}

theorem Uncut.middle (h : Uncut s) (np : ¬ Blocks.Primitive K n m a) :
    ∃ j : ℕ, 2 ≤ j ∧ (centers s).ncard = j+1 ∧ genericDegree K n m a = (2*j).choose j ∧
      ∃ e : Points K ι n m a ≃ Subsets (Fin (2*j)) j,
      SameAction (geometricAction K n m a) (subsetAction (Fin (2*j)) j) e := by
  have nt : ¬ Twice (geometricAction K n m a) := by
    intro tr
    apply np
    intro B hB
    by_cases eq : ∀ P Q, B.r P Q → P = Q
    · exact .inl eq
    push Not at eq
    obtain ⟨P,Q,r,ne⟩ := eq
    right
    intro U V
    by_cases uv : U = V
    · exact uv ▸ B.refl U
    obtain ⟨g,rfl,rfl⟩ := tr P Q U V ne uv
    exact hB g P Q r
  obtain ⟨Λ,_,j,c,lo,hi,_,e,act,_⟩ := h.nonsymmetric nt
  have eq : Fintype.card Λ = 2*j := by
    by_contra ne
    exact np (act.symm.primitive (subsetAction_primitive (by omega)))
  obtain ⟨d,hd⟩ := subset_relabel (Fintype.equivFinOfCardEq eq) j
  refine ⟨j,lo,act.subset_rank s hi,?_,_,act.trans hd⟩
  rw [← eq]
  exact subset_degree e

end ThreePlane.Exchange
