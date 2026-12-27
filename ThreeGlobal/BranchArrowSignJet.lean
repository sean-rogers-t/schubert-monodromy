module

public import ThreeGlobal.BranchArrowSignAxis
public import ThreeGlobal.BranchCoreDuo
public import ThreeGlobal.PairBlocksRank
public import Mathlib.Algebra.DualNumber

/-!
# First and second order coefficients for comparing two lifts
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

abbrev Dual (E : Type) [Field E] := DualNumber E
abbrev Mixed (E : Type) [Field E] := DualNumber (Dual E)
abbrev base (K E : Type) [Field K] [Field E] [Algebra K E] : Dual E →ₐ[K] E :=
  fstHom K E E
abbrev side (K E : Type) [Field K] [Field E] [Algebra K E] : Mixed E →ₐ[K] Dual E :=
  fstHom K (Dual E) (Dual E)

def other (K E : Type) [Field K] [Field E] [Algebra K E] : Mixed E →ₐ[K] Dual E where
  toFun x := ⟨x.fst.fst, x.snd.fst⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change fst (snd (x*y)) = _
    rw [DualNumber.snd_mul, fst_add, fst_mul, fst_mul]
    rfl
  commutes' _ := rfl

def jetFree (x : Dual E) : Mixed E := ⟨x,⟨x.snd,0⟩⟩

def jetKer (x : Dual E) : Mixed E := ⟨⟨0,x.fst⟩,⟨x.fst,x.snd + x.snd⟩⟩

theorem jet_mul (x y : Dual E) : jetFree x * jetKer y = jetKer (x * y) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · change x.fst * 0 = 0
    rw [mul_zero]
  · change x.fst*y.fst + x.snd*0 = x.fst*y.fst
    ring
  · change x.fst*y.fst + x.snd*0 = x.fst*y.fst
    ring
  change x.fst*(y.snd+y.snd) + x.snd*y.fst + (x.snd*y.fst + 0*0) = _
  change _ = (x*y).snd + (x*y).snd
  rw [DualNumber.snd_mul]
  ring

variable {J I B : Type}

theorem change_mul [Fintype J] (M : Matrix I J (DualNumber R))
    (N : Matrix J B (DualNumber R)) :
    (M*N).map snd = M.map fst * N.map snd + M.map snd * N.map fst := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, snd_sum,
    DualNumber.snd_mul, Finset.sum_add_distrib]

theorem jet_mul_mat [Fintype J] (M : Matrix I J (Dual E)) (N : Matrix J B (Dual E)) :
    M.map jetFree * N.map jetKer = (M*N).map jetKer ∧
    M.map jetKer * N.map jetFree = (M*N).map jetKer := by
  have aux (s : Finset J) (f : J → Dual E) : jetKer (∑ i ∈ s, f i) = ∑ i ∈ s, jetKer (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
      · rfl
      · rfl
      · rfl
      exact zero_add _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      generalize (∑ i ∈ s, f i) = a
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
      · exact (zero_add _).symm
      · rfl
      · rfl
      change (f i).snd+a.snd+((f i).snd+a.snd) = (f i).snd+(f i).snd+(a.snd+a.snd)
      abel
  have h (x y : Dual E) : jetKer x * jetFree y = jetKer (x*y) := by
    exact (mul_comm (jetKer x) (jetFree y)).trans ((jet_mul y x).trans (congrArg jetKer (mul_comm y x)))
  constructor <;> ext i k <;> simp only [Matrix.mul_apply, Matrix.map_apply, jet_mul, h, aux]

end Branch

end ThreePlane.Exchange
