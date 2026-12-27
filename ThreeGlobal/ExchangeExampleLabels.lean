module

public import ThreeGlobal.ExchangeExampleSolution
public import ThreeGlobal.ExchangeExampleFlags
public import ThreeGlobal.ExchangeImages

/-!
# Labels on all levels of the four-plane problem

Use the same basis and eigenvalue order for each j. Inclusion between
solutions is precisely inclusion of the corresponding subsets, even
when the two solutions have different dimensions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Module Matrix Equiv Letters
open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place

variable {K L : Type} [Field K] [Field L] [Algebra K L] {N j : ℕ} {u : Data N L}
    {A B : Cols N L} {g : Fin 4 → Frame L (Fin (N+N))}

theorem Joint.plane_injective (h : Joint A B) : Function.Injective (plane A B) := by
  intro s t he
  exact Finset.Subset.antisymm (h.plane_le.mp he.le) (h.plane_le.mp he.ge)

theorem level_equiv (hj : j ≤ N) (h : Joint A B) {d : Vec N L} (hd : Function.Injective d)
    (m : Middle g A B d) :
    ∃ e : ↥(solutions g (parts N j) (width N j)) ≃ Subsets (Fin N) j,
      ∀ P, P.val = plane A B (e P).val := by
  let f : Subsets (Fin N) j → ↥(solutions g (parts N j) (width N j)) :=
    fun s => ⟨_,plane_solves hj h m s.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t e
      exact Subtype.ext (h.plane_injective (congrArg Subtype.val e))
    intro P
    obtain ⟨s,hs,e⟩ := solutions_classified hj h m hd P.property
    exact ⟨⟨s,hs⟩,Subtype.ext e.symm⟩
  let e := Equiv.ofBijective f bij
  exact ⟨e.symm,fun P => congrArg Subtype.val (e.apply_symm_apply P).symm⟩

private theorem columns_le {s : Finset (Fin N)} {H : Space N L} :
    (axes L s).map A.mulVecLin ≤ H ↔ ∀ i ∈ s, A.col i ∈ H := by
  rw [Submodule.map_le_iff_le_comap,axes,Submodule.span_le]
  constructor
  · intro h i hi
    have e := h (show (Pi.single i (1 : L) : Vec N L) ∈ _ from ⟨⟨i,hi⟩,rfl⟩)
    change A *ᵥ Pi.single i 1 ∈ H at e
    rwa [Matrix.mulVec_single_one] at e
  rintro h _ ⟨i,rfl⟩
  change A *ᵥ Pi.single i.val 1 ∈ H
  rw [Matrix.mulVec_single_one]
  exact h i i.property

private theorem moved_columns (τ : L ≃ₐ[K] L) (p : Perm (Fin N)) (s : Finset (Fin N))
    (e : A.map τ = A.submatrix id p) {H : Space N L}
    (l : (axes L s).map A.mulVecLin ≤ H) :
    (axes L (s.map p.toEmbedding)).map A.mulVecLin ≤ conjugatePlane τ H := by
  apply columns_le.mpr
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
  have eq : (fun r => τ.symm (A.col (p k) r)) = A.col k := by
    funext r
    apply τ.symm_apply_eq.mpr
    exact (congrArg (fun M => M r k) e).symm
  apply (mem_conjugatePlane _ _ _).mpr
  change (fun r => τ.symm (A.col (p k) r)) ∈ H
  rw [eq]
  exact columns_le.mp l k hk

theorem Data.Maps.move_plane {τ : L ≃ₐ[K] L} {p : Perm (Fin N)}
    (m : Data.Maps τ u (u.reorder p)) (h : Joint u.A u.B) (s : Finset (Fin N)) :
    conjugatePlane τ (plane u.A u.B s) = plane u.A u.B (s.map p.toEmbedding) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (moved_columns τ p s m.first le_sup_left)
      (moved_columns τ p s m.second le_sup_right)
  rw [conjugatePlane_finrank]
  rw [plane,plane,h.paired_dim,h.paired_dim,axes_dim,axes_dim,Finset.card_map]

abbrev Sol (K : Type) [Field K] (N j : ℕ) :=
  ↥(solutions (geometricCell K (Fin 4) (N+N)) (parts N j) (width N j))

abbrev GroupOver (K : Type) [Field K] (N : ℕ) :=
  Generic K (Fin 4) (N+N) ≃ₐ[CellField K (Fin 4) (N+N)] Generic K (Fin 4) (N+N)

abbrev act (K : Type) [Field K] (N j : ℕ) : GroupOver K N →* Perm (Sol K N j) :=
  geometricAction K (N+N) (width N j) (parts N j)

theorem image_le_iff {E : Type} [Field E] [Algebra K E] {n : ℕ} (f : E →ₐ[K] L)
    (P Q : Submodule E (Fin n → E)) : fieldImage f P ≤ fieldImage f Q ↔ P ≤ Q := by
  refine ⟨fun h => ?_,fieldImage_mono f⟩
  have e : fieldImage f (P ⊓ Q) = fieldImage f P := by rw [image_inf,inf_eq_left.mpr h]
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by
    rw [← fieldImage_finrank f,e,fieldImage_finrank]))

end ThreePlane.Exchange.Four
