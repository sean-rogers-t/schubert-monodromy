module

public import ThreeGlobal.ExchangeLRPositiveCompact
public import ThreeGlobal.ExchangeLRPositiveDerivative

/-!
# A nonempty intersection admits a complementary coordinate cut

On the compact slice choose a plane maximizing the Euclidean norm of its
free entries. The actual pivots of this plane in all moving flags may
impose stronger conditions than requested. Their total codimension
equals the dimension of the chosen echelon cell.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Positive

open Module ThreePlane.Exchange
open Diag PairSystem Tangent Slice

variable {ι : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}
    {p : Fin k → Fin n} {R : ι → Fin k → Fin n}

private theorem attained (s : Inside a n m) (hr : ∀ i, StrictMono (R i))
    (le : R ≤ s.pos) :
    ∃ b : ι → Fin k → ℕ, ∃ t : Inside b n m, a ≤ b ∧ t.pos = R := by
  have size := s.size
  let b := fun i => Slice.label (R i)
  have t : Inside b n m :=
    ⟨s.size,fun i => label_mono (hr i),fun i j => (label_bound (hr i) j).trans (by omega)⟩
  refine ⟨b,t,?_,?_⟩
  · intro i j
    have h : (R i j).val ≤ m+j.val-a i j := le i j
    have h' : a i j ≤ m + j.val := (s.bound i j).trans (Nat.le_add_right ..)
    have u := Nat.sub_add_cancel h'
    change a i j ≤ n - k + j.val - (R i j).val
    rw [show n - k = m by omega]
    exact Nat.le_sub_of_add_le' ((Nat.add_le_add_right h _).trans u.le)
  funext i j
  apply Fin.ext
  have := (bounds (hr i) j).2
  simp only [Inside.pos,b,Slice.label]
  omega

variable [Fintype ι]

theorem tight_slice (s : Inside a n m) (hf : Free F) (sol : (planes F a m).Nonempty) :
    ∃ p : Fin k → Fin n, StrictMono p ∧ ∃ b : ι → Fin k → ℕ, Inside b n m ∧
      a ≤ b ∧ dim .upper p = total b ∧ Nonempty (Side .upper p F b m) := by
  obtain ⟨p,hp,non,compact⟩ := exists_compact s sol
  obtain ⟨X,hX,max⟩ := compact.exists_isMaxOn non (continuous_objective p).continuousOn
  obtain ⟨R,hr,fit⟩ := echelon_all hf hX.1.1.rank
  have le := (cuts_iff s hf hr fit).mp hX.2
  obtain ⟨b,t,ab,eq⟩ := attained s hr le
  have cut : cuts F b m (cols X) := of_fits t hf (by rw [eq]; exact fit)
  refine ⟨p,hp,b,t,ab,?_,⟨X,hX.1,cut⟩⟩
  rw [← t.sum,eq]
  obtain ⟨W,Z,hz,sol⟩ := fit
  have hx : Tangent.Normal .upper p X := hX.1
  refine extremal hp hr hf (Slice.unit hf) (equations_record hx hz sol) ?_
  intro v hv
  rw [point_record hx]
  have hm : Upper p (point v) := normal_fill .upper hp.injective v.1
  exact max (show point v ∈ slice p F a m from
    ⟨hm,(cuts_iff s hf hr (fits_of_residual hr hv)).mpr le⟩)

end ThreePlane.Compute.LR.Positive
