module

public import Schubert.PenProjection
public import Schubert.PenZariski
public import Schubert.SpecialSchubert

@[expose] public section

/-! # The one-input pencil theorem for all special Schubert problems

Fix any index. A general choice of the two flag bounds and all the
other planes gives a compact, path connected solution curve. Over the
complement of the finite branch set the full fundamental group action
is symmetric. At every branch value one point has the square chart,
and all the others are ordinary. The integral intersection number is
the degree also at branch values when lengths are retained.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global
open Divisorial MvPolynomial PenZariski
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

/-- Nonempty and dense for the Zariski topology tested in ordinary
frame coordinates. Density is stated as meeting every nonempty open. -/
def General {i : ι} (U : Set (Flag ℂ α β a i)) : Prop :=
  U.Nonempty ∧ MatrixOpen U ∧ ∀ V, MatrixOpen V → V.Nonempty → (U ∩ V).Nonempty

include hk hm pos cap total in
theorem main (i : ι) :
    ∃ U : Set (Flag ℂ α β a i), General U ∧
      ∀ P ∈ U, PencilTheorem P (sheetCount ℂ α β a hk) := by
  obtain ⟨R,nr,mono⟩ := symmetric_open hk hm cap total pos i
  obtain ⟨S,ns,ctrl⟩ := branch_open i hk hm cap total pos
  obtain ⟨T,nt,bad⟩ := PenBad.open_bad hk hm cap total pos i
  obtain ⟨U,nu,op,good⟩ := descend ℂ hk pos cap i (R*(S*T)) (mul_ne_zero nr (mul_ne_zero ns nt))
  refine ⟨U,⟨nu,(openFlags_iff _).mp op,fun V hv nv =>
    opens_meet ℂ hk pos cap op ((openFlags_iff _).mpr hv) nu nv⟩,fun P hp => ?_⟩
  obtain ⟨x,v,h,ne,rfl⟩ := good P hp
  rw [map_mul,map_mul] at ne
  have sym := mono x v h (left_ne_zero_of_mul ne)
  have c := ctrl x v h (left_ne_zero_of_mul (right_ne_zero_of_mul ne))
  have co := covering_on hk cap total _ sym.2.choose
  obtain ⟨fin,iff,sim⟩ := exceptional i x v h c
    (bad x v h (right_ne_zero_of_mul (right_ne_zero_of_mul ne)))
  have simp' := fun b hb => (sim b hb).2.2.2.1
  have pr := proper i x v h hk cap total c sym
  have hd := (degree_classification ℂ hk hm pos cap total).1
  let e := PenParam.homeomorph i x v h
  exact ⟨⟨e⟩,compact i _ e pr,connected _ hd sym fin simp',pr,co,full_monodromy sym,
    fin,iff,exact_branch _ co simp',sim,all_degrees i x v h hk hm cap total c,⟨x,v,h,rfl,c⟩⟩

end Schubert.OneInput

namespace Schubert.Special
open OneInput PenFlag Presentation

/-- The degree is the integral of the product of special classes.
There is no non-maximality hypothesis on the chosen index. -/
theorem pencil (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    letI : NeZero k := ⟨hk.ne'⟩
    let z := integrate k m (∏ i, sigma k m (a i))
    let d := z.toNat
    0 < z ∧ (d = 1 ↔ s ≤ k + 1 ∨ k ≤ (Finset.univ.filter fun i => a i = m).card + 1) ∧
    ∀ i : Fin s, ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧
      ∀ P ∈ U, PencilTheorem P d := by
  let : NeZero k := ⟨hk.ne'⟩
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have cap' : ∀ i, a i ≤ Fintype.card (Fin m) := by simpa
  have total' : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  obtain ⟨_,hp,one,_⟩ := schubert k m s a hk hm pos cap total
  refine ⟨hp,one,fun i => ?_⟩
  have h := OneInput.main hk' hm' pos cap' total' i
  rw [count hk' hm' cap' total' ℂ,Fintype.card_fin,Fintype.card_fin] at h
  rw [degree_formula,Int.toNat_natCast]
  exact h

end Schubert.Special
