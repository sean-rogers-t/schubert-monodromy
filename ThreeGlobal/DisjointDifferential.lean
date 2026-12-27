module

public import ThreeGlobal.DisjointChart
import Schubert.PenSimpleGeneric
import Mathlib.Tactic.Abel

/-!
# Infinitesimal criterion for any fixed pattern

Differentiate the equation Y G = F M. All basis velocities are free,
and the remaining variations must respect the given zero pattern.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Motion

open Matrix ThreePlane.Pair

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n m l : ℕ}
    {x : Vars ι n → L} {p : Entry ι n → Prop} {g : Bases ι n L}

def shift (M : Motions ι n L) (X : Changes ι n L) : Motions ι n L :=
  fun b => X (armTarget b) * M b - M b * X (armSource b)

/-- Full rank of the differential in the original bases. -/
def Regular (p : Entry ι n → Prop) (M : Motions ι n L) : Prop :=
  ∀ N : Motions ι n L, ∃ X : Changes ι n L, Supported p (N - shift M X)

private theorem leibniz (D : Derivation K L L) (U : Matrix (Fin m) (Fin n) L)
    (V : Matrix (Fin n) (Fin l) L) :
    (U * V).map D = U.map D * V + U * V.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem differential (g : Bases ι n L) (M : Motions ι n L) (D : Derivation K L L)
    (X : Changes ι n L) (hX : ∀ v, (g v).val.map D = (g v).val * X v)
    (N : Motions ι n L) (b : ArmArrow ι n) :
    (act g M b).map D = act g N b ↔ (M b).map D = N b - shift M X b := by
  have e := congrArg (fun U => U.map D) (act_eq g M b)
  simp only [leibniz, hX] at e
  rw [← Matrix.mul_assoc (act g M b), act_eq, Matrix.mul_assoc _ (X (armTarget b)),
    Matrix.mul_assoc _ (M b) (X _), ← Matrix.mul_add] at e
  rw [← eq_sub_iff_add_eq] at e
  rw [← Matrix.mul_sub] at e
  constructor
  · intro he
    rw [he, act_eq] at e
    have t := congrArg (fun U => ((g (armTarget b))⁻¹).val * U) e
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at t
    rw [t, shift]
    abel
  · intro he
    rw [he, shift] at e
    have e' : X (armTarget b) * M b +
        (N b - (X (armTarget b) * M b - M b * X (armSource b))) -
          M b * X (armSource b) = N b := by abel
    rw [e', ← act_eq g N b] at e
    have t := congrArg (fun U => U * ((g (armSource b))⁻¹).val) e
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at t
    exact t

theorem regular_of_independent [CharZero K] [Fintype ι]
    (hi : AlgebraicIndependent K (values (act g (mask p x)))) :
    Regular p (mask p x) := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  let : Fintype (Entry ι n) := Fintype.ofFinite _
  intro N
  obtain ⟨D, hD⟩ := Schubert.PenSimple.prescribe hi (values (act g N))
  let X : Changes ι n L := fun v => ((g v)⁻¹).val * (g v).val.map D
  have hX (v) : (g v).val.map D = (g v).val * X v := by
    unfold X
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  refine ⟨X, ?_⟩
  intro b i j ht
  have he : (act g (mask p x) b).map D = act g N b := by
    ext u v
    exact hD ⟨b,u,v⟩
  have hu := (differential g (mask p x) D X hX N b).mp he
  rw [Pi.sub_apply, ← hu, Matrix.map_apply] at ht
  exact supported p x b i j (fun h => ht (by rw [h, map_zero]))

theorem independent_of_regular [CharZero K] [Fintype ι]
    (hi : AlgebraicIndependent K x) (hg : ∀ v, (g v).val = vertexMatrix x v)
    (h : Regular p (mask p x)) : AlgebraicIndependent K (values (act g (mask p x))) := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  let : Fintype (Vars ι n) := Fintype.ofFinite _
  rw [algebraicIndependent_iff_separating_derivations]
  intro t
  let target : Motions ι n L := fun b => Matrix.of fun i j => if (⟨b,i,j⟩ : Entry ι n) = t then 1 else 0
  obtain ⟨N,hN⟩ := act_surjective g target
  obtain ⟨X,hX⟩ := h N
  let u : Vars ι n → L := Sum.elim (fun v => ((g v.1).val * X v.1) v.2.1 v.2.2)
    (values (N - shift (mask p x) X))
  obtain ⟨D,hD⟩ := Schubert.PenSimple.prescribe hi u
  have hd (v) : (g v).val.map D = (g v).val * X v := by
    rw [hg v]
    ext i j
    have hu : D (x (.inl ⟨v,i,j⟩)) = ((g v).val * X v) i j := hD _
    rw [hg] at hu
    exact hu
  have he (b) : (act g (mask p x) b).map D = target b := by
    rw [← hN, differential g (mask p x) D X hd N b]
    ext i j
    simp only [Matrix.map_apply, mask, Matrix.of_apply]
    split
    · exact hD (.inr ⟨b,i,j⟩)
    next hn =>
      rw [map_zero]
      exact (by_contra fun hv => hn (hX b i j hv)).symm
  have ht (s) : D (values (act g (mask p x)) s) = if s = t then 1 else 0 :=
    congrArg (fun M => M s.2.1 s.2.2) (he s.1)
  exact ⟨D, by rw [ht, ite_eq_left rfl]; exact one_ne_zero,
    fun s hs => by rw [ht, ite_eq_right hs]⟩

end ThreePlane.Profile.Motion
