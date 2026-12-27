module

public import ThreeGlobal.ExchangeExampleData
import Mathlib.Tactic.FinCases

/-!
# Generic flags with a prescribed symmetric action

The entries of the four complete frames are algebraically independent.
Every permutation of the N diagonal labels is realized over their field,
by making the same change on the columns of the common basis and the
rows of all four change-of-basis matrices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four.Data

open Matrix Equiv

variable {N : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] {u v : Data N L}

def firstCols (u : Data N L) (i : Fin 4) : Cols N L := blocks u.A u.B u.d i * u.C i

def entries (u : Data N L) (t : Fin 4 × Fin (N+N) × Fin (N+N)) : L :=
  joinCols (u.firstCols t.1) (u.tail t.1) t.2.2 t.2.1

private theorem derivative_blocks {D : Derivation K L L} (m : Maps D u v) (i : Fin 4) :
    (blocks u.A u.B u.d i).map D = velocity u.B u.d v.A v.B v.d i := by
  fin_cases i
  · exact m.first
  · exact m.second
  · change (u.A + u.B).map D = v.A + v.B
    rw [Matrix.map_add _ (map_add D),m.first,m.second]
  change (u.A + u.B * diagonal u.d).map D = v.A + v.B * diagonal u.d + u.B * diagonal v.d
  ext r j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.mul_diagonal,map_add,
    Derivation.leibniz, smul_eq_mul,m.eigen]
  have a : D (u.A r j) = v.A r j := congrArg (fun M => M r j) m.first
  have b : D (u.B r j) = v.B r j := congrArg (fun M => M r j) m.second
  rw [a,b]
  ring

private theorem derivative_cols {D : Derivation K L L} (m : Maps D u v) (i : Fin 4) :
    (u.firstCols i).map D =
      velocity u.B u.d v.A v.B v.d i * u.C i + blocks u.A u.B u.d i * v.C i := by
  rw [firstCols,← derivative_blocks m,← m.basis i]
  ext r j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable [CharZero K]

theorem Free.entries (h : u.Free K) : AlgebraicIndependent K u.entries := by
  apply independent_iff.mpr
  intro z
  let M : Fin 4 → Cols N L := fun i => Matrix.of fun r j => z (i,Fin.castAdd N j,r)
  let T : Fin 4 → Cols N L := fun i => Matrix.of fun r j => z (i,Fin.natAdd N j,r)
  obtain ⟨P,Q,e,Z,hz⟩ := h.joint.velocity_onto h.distinct u.C h.invertible M
  obtain ⟨D,m⟩ := h.prescribe ⟨P,Q,e,Z,T⟩
  refine ⟨D,?_⟩
  rintro ⟨i,j,r⟩
  unfold Data.entries
  dsimp only
  cases j using Fin.addCases with
  | left j =>
    rw [join_left]
    exact congrArg (fun V => V r j) ((derivative_cols m i).trans (hz i))
  | right j =>
    rw [join_right]
    exact congrArg (fun V => V r j) (m.right i)

omit [CharZero K] in
private theorem reordered_block {τ : L ≃ₐ[K] L} {p : Perm (Fin N)} (m : Maps τ u (u.reorder p))
    (i : Fin 4) (r : Fin (N+N)) (j : Fin N) :
    τ (blocks u.A u.B u.d i r j) = blocks u.A u.B u.d i r (p j) := by
  have a : τ (u.A r j) = u.A r (p j) := congrArg (fun M => M r j) m.first
  have b : τ (u.B r j) = u.B r (p j) := congrArg (fun M => M r j) m.second
  have c : τ (u.d j) = u.d (p j) := m.eigen j
  fin_cases i
  · exact a
  · exact b
  · change τ ((u.A + u.B) r j) = (u.A + u.B) r (p j)
    rw [Matrix.add_apply, Matrix.add_apply,map_add,a,b]
  change τ ((u.A + u.B * diagonal u.d) r j) = (u.A + u.B * diagonal u.d) r (p j)
  simp only [Matrix.add_apply,Matrix.mul_diagonal,map_add,map_mul,a,b,c]

omit [CharZero K] in
theorem Maps.fixed_entries {τ : L ≃ₐ[K] L} {p : Perm (Fin N)}
    (m : Maps τ u (u.reorder p)) (t) : τ (u.entries t) = u.entries t := by
  rcases t with ⟨i,j,r⟩
  unfold Data.entries
  dsimp only
  cases j using Fin.addCases with
  | right j =>
    rw [join_right]
    exact congrArg (fun M => M r j) (m.right i)
  | left j =>
    rw [join_left,firstCols,Matrix.mul_apply,map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp p
      (fun k => blocks u.A u.B u.d i r k * u.C i k j))
    intro k _
    rw [map_mul,reordered_block m]
    exact congrArg (_ * ·) (congrArg (fun M => M k j) (m.basis i))

theorem Free.permute [IsAlgClosed L] (h : u.Free K) (p : Perm (Fin N)) :
    ∃ τ : L ≃ₐ[K] L, Maps τ u (u.reorder p) := by
  obtain ⟨τ,ht⟩ := match_parameters (show AlgebraicIndependent K u.values from h)
    (show AlgebraicIndependent K (u.reorder p).values from h.reorder p)
  exact ⟨τ,maps_iff.mpr ht⟩

end ThreePlane.Exchange.Four.Data
