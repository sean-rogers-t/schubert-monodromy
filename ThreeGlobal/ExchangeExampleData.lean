module

public import ThreeGlobal.ExchangeExampleVelocity
public import ThreeGlobal.ExchangeOrbitField
import ThreeGlobal.ProfileJacobian
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Independent parameters for the four frames

Use one common basis, N diagonal entries, a basis change for each of
the four middle planes and arbitrary last columns for each flag.
Simultaneous permutations of the eigenlines preserve independence.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Matrix ThreePlane.Profile Equiv

structure Data (N : ℕ) (L : Type) where
  A : Cols N L
  B : Cols N L
  d : Vec N L
  C : Fin 4 → Sq N L
  tail : Fin 4 → Cols N L

abbrev Slot (N : ℕ) :=
  (Fin (N+N) × Fin (N+N)) ⊕ Fin N ⊕
    (Fin 4 × Fin N × Fin N) ⊕ (Fin 4 × Fin (N+N) × Fin N)

variable {N : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

namespace Data

def values (u : Data N L) : Slot N → L :=
  Sum.elim (fun t => joinCols u.A u.B t.1 t.2)
    (Sum.elim u.d (Sum.elim (fun t => u.C t.1 t.2.1 t.2.2) (fun t => u.tail t.1 t.2.1 t.2.2)))

def unpack (x : Slot N → L) : Data N L where
  A := Matrix.of fun r j => x (.inl (r,Fin.castAdd N j))
  B := Matrix.of fun r j => x (.inl (r,Fin.natAdd N j))
  d := fun j => x (.inr (.inl j))
  C i := Matrix.of fun r j => x (.inr (.inr (.inl (i,r,j))))
  tail i := Matrix.of fun r j => x (.inr (.inr (.inr (i,r,j))))

omit [Field L] in
theorem unpack_values (x : Slot N → L) : (unpack x).values = x := by
  funext t
  rcases t with ⟨i,j⟩ | i | t | t
  · cases j using Fin.addCases with
    | left j => exact join_left _ _ i j
    | right j => exact join_right _ _ i j
  all_goals rfl

structure Maps (f : L → L) (u v : Data N L) : Prop where
  first : u.A.map f = v.A
  second : u.B.map f = v.B
  eigen : ∀ i, f (u.d i) = v.d i
  basis : ∀ i, (u.C i).map f = v.C i
  right : ∀ i, (u.tail i).map f = v.tail i

omit [Field L] in
theorem maps_iff {f : L → L} {u v : Data N L} :
    Maps f u v ↔ ∀ t, f (u.values t) = v.values t := by
  constructor
  · intro h t
    rcases t with ⟨i,j⟩ | i | ⟨i,r,j⟩ | ⟨i,r,j⟩
    · change f (joinCols u.A u.B i j) = joinCols v.A v.B i j
      cases j using Fin.addCases with
      | left j => rw [join_left,join_left,← h.first]; rfl
      | right j => rw [join_right,join_right,← h.second]; rfl
    · exact h.eigen i
    · exact congrArg (fun M => M r j) (h.basis i)
    exact congrArg (fun M => M r j) (h.right i)
  intro h
  refine ⟨?_,?_,fun i => h (.inr (.inl i)),?_,?_⟩
  · ext r j
    have e : f (joinCols u.A u.B r (Fin.castAdd N j)) = joinCols v.A v.B r (Fin.castAdd N j) :=
      h (.inl (r,Fin.castAdd N j))
    rwa [join_left,join_left] at e
  · ext r j
    have e : f (joinCols u.A u.B r (Fin.natAdd N j)) = joinCols v.A v.B r (Fin.natAdd N j) :=
      h (.inl (r,Fin.natAdd N j))
    rwa [join_right,join_right] at e
  · intro i
    ext r j
    exact h (.inr (.inr (.inl (i,r,j))))
  intro i
  ext r j
  exact h (.inr (.inr (.inr (i,r,j))))

def Free (K : Type) [Field K] [Algebra K L] (u : Data N L) : Prop :=
  AlgebraicIndependent K u.values

variable {u v : Data N L}

private theorem det_ne {m : ℕ} (M : Sq m L)
    (h : AlgebraicIndependent K (fun t : Fin m × Fin m => M t.1 t.2)) : M.det ≠ 0 := by
  intro e
  apply det_mvPolynomialX_ne_zero (Fin m) K
  apply h.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval,e]

theorem Free.joint (h : u.Free K) : Joint u.A u.B :=
  det_ne (joinCols u.A u.B) ((show AlgebraicIndependent K u.values from h).comp Sum.inl
    Sum.inl_injective)

theorem Free.distinct (h : u.Free K) : Function.Injective u.d := by
  intro i j e
  have t := (show AlgebraicIndependent K u.values from h).injective
    (a₁ := .inr (.inl i)) (a₂ := .inr (.inl j)) e
  exact Sum.inl.inj (Sum.inr.inj t)

theorem Free.invertible (h : u.Free K) (i : Fin 4) : (u.C i).det ≠ 0 := by
  apply det_ne (K := K)
  exact (show AlgebraicIndependent K u.values from h).comp
    (fun t => .inr (.inr (.inl (i,t)))) (by intro x y e; simpa using e)

theorem exists_free (K : Type) [Field K] (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L) (u : Data N L), u.Free K := by
  let T := FractionRing (MvPolynomial (Slot N) K)
  let L := AlgebraicClosure T
  let f := IsScalarTower.toAlgHom K T L
  have hi := (free_variables K (Slot N)).map (f := f) f.injective.injOn
  refine ⟨L,inferInstance,inferInstance,inferInstance,
    unpack (f ∘ algebraMap (MvPolynomial (Slot N) K) T ∘ MvPolynomial.X),?_⟩
  unfold Free
  rwa [unpack_values]

variable [CharZero K]

theorem independent_iff {I : Type} [Fintype I] {x : I → L} :
    AlgebraicIndependent K x ↔ ∀ z : I → L, ∃ D : Derivation K L L, ∀ t, D (x t) = z t := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  rw [algebraicIndependent_iff_separating_derivations]
  constructor
  · intro h z
    choose D hn hz using h
    let δ := ∑ i, (z i / D i (x i)) • D i
    refine ⟨δ,fun t => ?_⟩
    change (δ : L →ₗ[K] L) (x t) = _
    unfold δ
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply,Finset.sum_eq_single t]
    · rw [Derivation.coeFn_coe,smul_apply,smul_eq_mul,div_mul_cancel₀ _ (hn t)]
    · intro i _ ne
      rw [Derivation.coeFn_coe,smul_apply,hz i t (Ne.symm ne),smul_zero]
    simp
  intro h i
  obtain ⟨D,hd⟩ := h (fun t => if t = i then 1 else 0)
  exact ⟨D,by rw [hd,ite_eq_left rfl]; exact one_ne_zero,
    fun t ht => by rw [hd,ite_eq_right ht]⟩

theorem Free.prescribe (h : u.Free K) (v : Data N L) :
    ∃ D : Derivation K L L, Maps D u v := by
  obtain ⟨D,hd⟩ := independent_iff.mp (show AlgebraicIndependent K u.values from h) v.values
  exact ⟨D,maps_iff.mpr hd⟩

def reorder (u : Data N L) (p : Perm (Fin N)) : Data N L where
  A := u.A.submatrix id p
  B := u.B.submatrix id p
  d := u.d ∘ p
  C i := (u.C i).submatrix p id
  tail := u.tail

theorem Free.reorder (h : u.Free K) (p : Perm (Fin N)) : (u.reorder p).Free K := by
  apply independent_iff.mpr
  intro z
  let v := unpack z
  obtain ⟨D,m⟩ := h.prescribe (v.reorder p.symm)
  have hm : Maps D (u.reorder p) v := by
    refine ⟨?_,?_,?_,?_,m.right⟩
    · ext r j
      have := congrArg (fun M => M r (p j)) m.first
      simpa [Data.reorder] using this
    · ext r j
      have := congrArg (fun M => M r (p j)) m.second
      simpa [Data.reorder] using this
    · intro j
      simpa [Data.reorder] using m.eigen (p j)
    intro i
    ext r j
    have := congrArg (fun M => M (p r) j) (m.basis i)
    simpa [Data.reorder] using this
  refine ⟨D,?_⟩
  rw [← unpack_values z]
  exact maps_iff.mp hm

end Data
end ThreePlane.Exchange.Four
