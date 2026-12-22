module

public import Schubert.PenActual
public import Schubert.PenMember

@[expose] public section

/-! # A uniform principal-open criterion on adapted presentations -/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap Analytic Global PenMotion PenPresent PenTopo MvPolynomial

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (pos : ∀ i, 0 < a i)
    (i : ι)

include hk hm cap total pos

theorem symmetric_open :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v), aeval (Sum.elim x v) R ≠ 0 →
        Symmetric (flagOf i x v h) (Divisorial.sheetCount ℂ α β a hk) := by
  classical
  obtain ⟨p,np,ok⟩ := PenAvoid.nonempty_good hk hm cap total
  obtain ⟨R,nr,lab,zero⟩ := PenFamily.family (slots α β a i) p np
  refine ⟨MvPolynomial.map (algebraMap ℚ ℂ) R,?_,fun x v h hx => ?_⟩
  · exact fun bad => nr (MvPolynomial.map_injective (algebraMap ℚ ℂ)
      (algebraMap ℚ ℂ).injective (bad.trans (map_zero _).symm))
  rw [aeval_eq_eval,eval_map] at hx
  have mem : aeval (Sum.elim x v) R ≠ 0 := hx
  have good := zero ⟨_,mem⟩
  change aeval (PenFamily.y (slots α β a i) (Sum.elim x v) 0) p ≠ 0 at good
  rw [PenFamily.y_zero] at good
  exact symmetric_of_family hk hm cap total pos i x v h np ok nr lab zero mem
    (connected i x v h ok good)

/-- For each choice of the moving index, on a nonempty open of actual flags,
the restriction of the incidence to all transverse pencil members is a
cover with the full symmetric group on the solutions. -/
theorem symmetric :
    ∃ U : Set (Flag ℂ α β a i), U.Nonempty ∧ OpenFlags U ∧
      ∀ P ∈ U, Symmetric P (Divisorial.sheetCount ℂ α β a hk) := by
  obtain ⟨R,nr,ok⟩ := symmetric_open hk hm cap total pos i
  obtain ⟨U,nu,op,hu⟩ := descend ℂ hk pos cap i R nr
  refine ⟨U,nu,op,fun P hp => ?_⟩
  obtain ⟨x,v,h,mem,rfl⟩ := hu P hp
  exact ok x v h mem

end Schubert.OneInput
