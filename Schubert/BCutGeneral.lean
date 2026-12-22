module

public import Schubert.BCutAux
public import Schubert.BCutLines

@[expose] public section

/-! # The pencil theorem with all auxiliary sections on a common dense open -/

noncomputable section
namespace Schubert.BCut
open PenFlag PenZariski OneInput Divisorial MvPolynomial
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)

include hk pos cap in
theorem general_inter {i : ι} {U V : Set (Flag ℂ α β a i)}
    (u : General U) (v : MatrixOpen V) (nv : V.Nonempty) : General (U ∩ V) := by
  have nuv := u.2.2 V v nv
  have op : OpenFlags (U ∩ V) := by
    rintro x w h ⟨hu,hv⟩
    obtain ⟨p,np,up⟩ := (openFlags_iff _).mpr u.2.1 x w h hu
    obtain ⟨q,nq,vq⟩ := (openFlags_iff _).mpr v x w h hv
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero np nq,?_⟩
    intro y z k hy
    rw [map_mul] at hy
    exact ⟨up _ _ k (left_ne_zero_of_mul hy),vq _ _ k (right_ne_zero_of_mul hy)⟩
  exact ⟨nuv,(openFlags_iff _).mp op,fun _ h n =>
    opens_meet ℂ hk pos cap op ((openFlags_iff _).mpr h) nuv n⟩

include hk hm pos cap total in
/-- The same unmarked pencil admits the auxiliary sections, with line
intersections and no solution through the lower bound. -/
theorem general (i : ι) :
    ∃ U : Set (Flag ℂ α β a i), General U ∧
      ∀ P ∈ U, PencilTheorem P (sheetCount ℂ α β a hk) ∧ Cuts P := by
  obtain ⟨U,gen,ok⟩ := OneInput.main hk hm pos cap total i
  obtain ⟨R,nR,aux⟩ := aux_open hk hm pos cap total i
  obtain ⟨S,nS,clean⟩ := clean_open pos cap total i
  obtain ⟨V,nv,op,good⟩ := descend ℂ hk pos cap i (R*S) (mul_ne_zero nR nS)
  refine ⟨U ∩ V,general_inter hk pos cap gen ((openFlags_iff _).mp op) nv,?_⟩
  rintro P ⟨hu,hv⟩
  obtain ⟨x,v,h,hn,rfl⟩ := good P hv
  rw [map_mul] at hn
  obtain ⟨pl,hyp⟩ := aux x v h (left_ne_zero_of_mul hn)
  have sep := (clean x v (right_ne_zero_of_mul hn)).separated h
  exact ⟨ok _ hu,pl,hyp,sep.lines (ok _ hu),sep.avoids⟩

end Schubert.BCut
