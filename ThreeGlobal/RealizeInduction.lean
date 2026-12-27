module

public import ThreeGlobal.RealizeOccurrence

/-!
# Reduction of the inverse problem to one four-rectangle extension

The reduction respects all subset levels, including middle ones. The
single geometric extension hypothesis only concerns problems already
known to have full independent permutation towers.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Letters ThreePlane.Frame

variable {K Q P I Y : Type} [Field K] [Group Q] [Group P] [CharZero K]
  {q : Q →* Perm I} {α : P →* Perm Y} {j : ℕ}

def FourExtension (K : Type) [Field K] : Prop :=
  ∀ {ι : Type} [Fintype ι] {n m k : ℕ} {a : ι → Fin k → ℕ}, Shape a n m →
    Full (geometricAction K n m a) → ∀ {j N : ℕ}, 1 ≤ j → 2*j ≤ N →
    ∃ e, Wrap (geometricAction K (n+(N+N)) (width m N j) (parts a m N j))
      (subsetAction (Fin N) j) (geometricAction K n m a) e

omit [CharZero K] in
theorem FourExtension.layer [Fintype I] (ext : FourExtension K)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card I) (inner : Full α) (occ : Occurs K α) :
    Occurs K (wreath (subsetAction I j) α) := by
  obtain ⟨ι,t,n,m,k,a,s,e,h⟩ := occ
  obtain ⟨d,hg⟩ := ext s (inner.transfer h.symm) lo hi
  have l := relabel_same (Fintype.equivFin I).symm j
  exact ⟨Fin 4 ⊕ ι,inferInstance,_,_,_,_,shape s (by omega : j ≤ Fintype.card I),_,
    (hg.same.trans (wreath_left l _)).trans (wreath_right _ h)⟩

omit [CharZero K] in
theorem FourExtension.tower (ext : FourExtension K) (base : Full q)
    (inner : Full α) (occ : Occurs K α) : Occurs K (wreath q α) := by
  induction base generalizing P Y with
  | @point _ _ _ a one =>
    obtain ⟨_,h⟩ := point_wreath (q := a) α one
    exact occ.transfer h.symm
  | @layer G Ω H J Λ _ _ _ _ π h r B e prev lo hi inv allowed stage ih =>
    rw [allowed rfl] at stage
    have hπ := (wrap_iff.mpr stage).same
    have full := full_wreath (full_subset lo hi) inner
    have known := ih full (ext.layer lo hi inner occ)
    exact known.transfer ((wreath_left hπ α).trans (wreath_assoc h _ α)).symm

theorem FourExtension.realize (ext : FourExtension K) (base : Full q) : Occurs K q := by
  let p := MonoidHom.id (Perm Unit)
  have one : ∃ i : Unit, ∀ x, x = i := ⟨(),fun _ => rfl⟩
  have h : Full p := .point one
  obtain ⟨_,e⟩ := wreath_point (α := p) q one
  exact (ext.tower base h (occurs_point K one)).transfer e

end ThreePlane.Exchange.Realize
