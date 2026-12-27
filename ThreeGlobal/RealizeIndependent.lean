module

public import ThreeGlobal.RealizeExtendAdapted

/-!
# Independent inner actions at separated four-rectangle planes

The statements use the generic column field over algebraically closed
outer constants. The only monodromy hypothesis is that the original
inner Schubert action is a full tower. In particular the actions of
the projected problems need no extra hypotheses.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Wreath ThreePlane.Frame Module MvPolynomial

variable {K L F ι I : Type} [Field K] [Field F] [Field L] [Algebra F L]
  [CharZero K] [IsAlgClosed K] [Fintype ι] [Fintype I] [IsAlgClosure F L]
  {n k m q d u : ℕ} [Algebra (ParameterRing K ι (Fin (q+n)) d) F]
  [IsFractionRing (ParameterRing K ι (Fin (q+n)) d) F] {a : ι → Fin k → ℕ}
  {A M : Submodule K (Vector K d)}

abbrev InnerPoints (F L : Type) [Field F] [Field L] [Algebra F L] (q n : ℕ)
    [Algebra (ParameterRing K ι (Fin (q+n)) d) F] (A M : Submodule K (Vector K d))
    (a : ι → Fin k → ℕ) (m : ℕ) :=
  projectedPoints F L A M (paddedSteps n q m a) lowerRanks k

theorem projected_individual (s : Shape a n m) (dis : Disjoint A M)
    (size : finrank K A + (q+n) = d) (dim : finrank K M = n) :
    ∃ e : Geo K n m a ≃ InnerPoints F L q n A M a m,
      Individual (geometricAction K n m a) e := by
  let R := ParameterRing K ι (Fin (q+n)) d
  let : Algebra K F := ((algebraMap R F).comp C).toAlgebra
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq' rfl
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨g,z,ad⟩ := split_basis (by omega : q+n ≤ d) dis size dim
  exact individual_adapted s rfl (basis_over g) (fixed_over z) ad.over

variable {A : I → Submodule K (Vector K d)} {G : Fin 4 → Submodule K (Vector K d)}

theorem four_independent (s : Shape a n m) (full : Full (geometricAction K n m a))
    (pos : Position G) (out : ∀ i, Outside G u (A i)) (distinct : Function.Injective A)
    (size : u+u+(q+n) = d) (dim : finrank K ↥(residual G) = n) (lo : 1 ≤ u) :
    ∃ e : ∀ i, Geo K n m a ≃ InnerPoints F L q n (A i) (residual G) a m,
      (∀ i, Individual (geometricAction K n m a) (e i)) ∧
      ∀ p : I → (ThreePlane.Place.Generic K ι n ≃ₐ[CellField K ι n] ThreePlane.Place.Generic K ι n),
        ∃ g : L ≃ₐ[F] L, ∀ i y,
        (e i (geometricAction K n m a (p i) y)).val = conjugatePlane g (e i y).val := by
  classical
  let R := ParameterRing K ι (Fin (q+n)) d
  have : CharZero F := charZero_of_injective_ringHom
    ((algebraMap R F).comp C).injective
  have : CharZero L := charZero_of_injective_ringHom (algebraMap F L).injective
  choose e he using fun i => projected_individual (F := F) (L := L) (q := q)
    s (pos.split.mono_left (out i).le) (by rw [(out i).dim,size]) dim
  exact ⟨e,he,choices_four full (by rw [Fintype.card_fin]; omega) pos out distinct he⟩

end ThreePlane.Exchange.Realize
