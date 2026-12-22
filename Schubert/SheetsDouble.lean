module

public import Schubert.PairConjugate

@[expose] public section

/-!
# Double transitivity of the geometric solutions

The input field of independent frames gives one orbit on ordered
pairs of distinct solutions. Restriction of those same permutations
establishes the corresponding assertion over the actual generic
residue field of the input Grassmannians.
-/

noncomputable section
namespace Schubert.Sheets
open FrameMap Intrinsic Relative Global

universe u

variable {k F S K L α β ι : Type u} [Field k] [Field F] [Field S] [Field K] [Field L]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra k F] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
  [Algebra k K] [Algebra F K] [IsScalarTower k F K]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

namespace Cover

variable (C : Cover k y z)

theorem graphs_ne {f g : S →ₐ[F] K} (h : C.sheets f ≠ C.sheets g) :
    (C.toLift g).val.1.1 ≠ (C.toLift f).val.1.1 := by
  intro eq
  apply h
  apply Subtype.ext
  change graph (C.toLift f).val = graph (C.toLift g).val
  rw [graph,graph,eq]

theorem map_graph (σ : K ≃ₐ[F] K) {f g : S →ₐ[F] K}
    (h : (C.toLift f).val.1.1.map σ = (C.toLift g).val.1.1) :
    C.action σ (C.sheets f) = C.sheets g := by
  rw [C.action_sheet]
  apply Subtype.ext
  change LinearMap.range (ChartInputs.inc ((C.toLift f).val.1.1.map σ).mulVecLin) =
    LinearMap.range (ChartInputs.inc (C.toLift g).val.1.1.mulVecLin)
  rw [h]

theorem double_transitive [CharZero k] [Normal F K] [IsAlgClosed K]
    {P Q P' Q' : Fiber (a:=a) K y} (h : P ≠ Q) (h' : P' ≠ Q') :
    ∃ σ : K ≃ₐ[F] K, C.action σ P = P' ∧ C.action σ Q = Q' := by
  obtain ⟨f,rfl⟩ := C.sheets.surjective P
  obtain ⟨g,rfl⟩ := C.sheets.surjective Q
  obtain ⟨f',rfl⟩ := C.sheets.surjective P'
  obtain ⟨g',rfl⟩ := C.sheets.surjective Q'
  obtain ⟨σ,hf,hg⟩ := Pair.conjugate ⟨C.hk,C.hm,C.cap,C.total⟩ C.independent C.full
    (C.toLift f) (C.toLift g) (C.toLift f') (C.toLift g') (C.graphs_ne h) (C.graphs_ne h')
  exact ⟨σ,C.map_graph σ hf,C.map_graph σ hg⟩

theorem unframed_double_transitive [CharZero k] (B : Inputs L α β (Model.inputRanks α β a))
    {e : Geometric B ≃ Fiber (a:=a) (AlgebraicClosure F) y} (comp : C.Compatible B e)
    {P Q P' Q' : Geometric B} (h : P ≠ Q) (h' : P' ≠ Q') :
    ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
      unframedAction (Nat.add_pos_left C.hk _) B τ P = P' ∧
      unframedAction (Nat.add_pos_left C.hk _) B τ Q = Q' := by
  obtain ⟨σ,hσ,hσ'⟩ := C.double_transitive (e.injective.ne h) (e.injective.ne h')
  obtain ⟨τ,hτ⟩ := comp σ
  exact ⟨τ,e.injective ((hτ P).trans hσ),e.injective ((hτ Q).trans hσ')⟩

end Cover

theorem generic_double_transitive (k : Type u) [Field k] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    let b := genericInput k α β a hk
    let L := ((Base k α β a).residueField b).carrier
    let B := residueInputs k b
    ∀ P Q P' Q' : Geometric B, P ≠ Q → P' ≠ Q' →
      ∃ τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
        unframedAction (Nat.add_pos_left hk _) B τ P = P' ∧
        unframedAction (Nat.add_pos_left hk _) B τ Q = Q' := by
  obtain ⟨_,_,_,_,_,_,C,_,e,comp⟩ := generic_residue k hk hm cap total
  exact fun _ _ _ _ h h' => C.unframed_double_transitive _ comp h h'

end Schubert.Sheets
