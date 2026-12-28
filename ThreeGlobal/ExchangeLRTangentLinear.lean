module

public import ThreeGlobal.ExchangeLRTangentData
public import ThreeGlobal.ExchangeLRTangentDim
import Mathlib.Tactic.Abel

/-!
# The simultaneous linearization and its dimensions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Module

variable {ι : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n} {b : Mode}
  {F : ι → Mat n n} {X : Mat n k} {W : ι → Mat k k}

def record (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n)
    (U : Mat n k) (A : ι → Mat k k) (B : ι → Mat n k) : Vars b P R :=
  (read b P U, fun i r j => A i r j, fun i => read .upper (R i) (B i))

def delta (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n)
    (F : ι → Mat n n) (X : Mat n k) (W : ι → Mat k k) :
    Vars b P R →ₗ[ℂ] (ι → Mat n k) where
  toFun v i := put b P v.1 * W i + X * Matrix.of (v.2.1 i) -
    F i * put .upper (R i) (v.2.2 i)
  map_add' v w := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,← Matrix.of_add_of,
      Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c v := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,← Matrix.smul_of,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,RingHom.id_apply]

theorem delta_record {U : Mat n k} (A : ι → Mat k k) {B : ι → Mat n k}
    (hu : Moves b P U) (hb : ∀ i, Moves .upper (R i) (B i)) (i : ι) :
    delta b P R F X W (record b P R U A B) i = U * W i + X * A i - F i * B i := by
  change put b P (read b P U) * W i + X * A i -
    F i * put .upper (R i) (read .upper (R i) (B i)) = _
  rw [put_read hu,put_read (hb i)]

theorem rigid_of_injective (hi : Function.Injective (delta b P R F X W)) :
    Rigid b P R F X W := by
  intro U A B hu hb eq
  have h : record b P R U A B = 0 := by
    apply hi
    rw [map_zero]
    exact funext fun i => (delta_record A hu hb i).trans (sub_eq_zero.mpr (eq i))
  have u : read b P U = 0 := congrArg Prod.fst h
  have a : A = 0 := congrArg (fun z => z.2.1) h
  have z (i : ι) : read .upper (R i) (B i) = 0 := congrArg (fun z => z.2.2 i) h
  refine ⟨?_,a,funext fun i => ?_⟩
  · rw [← put_read hu,u,map_zero]
  rw [← put_read (hb i),z,map_zero]
  rfl

theorem Rigid.kernel (h : Rigid b P R F X W) (v : Vars b P R)
    (hv : delta b P R F X W v = 0) : v = 0 := by
  obtain ⟨u,a,z⟩ := h (put b P v.1) (fun i => Matrix.of (v.2.1 i))
    (fun i => put .upper (R i) (v.2.2 i)) (put_moves _ _ _) (fun _ => put_moves _ _ _)
    (fun i => sub_eq_zero.mp (congrFun hv i))
  refine Prod.ext ?_ (Prod.ext a (funext fun i => ?_))
  · change v.1 = 0
    rw [← read_put b P v.1,u]
    rfl
  have e : put .upper (R i) (v.2.2 i) = 0 := congrFun z i
  change v.2.2 i = 0
  rw [← read_put .upper (R i) (v.2.2 i),e]
  rfl

variable [Fintype ι]

theorem dimensions (b : Mode) (hp : StrictMono P) (hr : ∀ i, StrictMono (R i)) :
    finrank ℂ (Vars b P R) + ∑ i, codim (R i) =
      dim b P + finrank ℂ (ι → Mat n k) := by
  have le := Fintype.card_le_of_injective _ hp.injective
  rw [Fintype.card_fin,Fintype.card_fin] at le
  have f (i : ι) : k*k + dim .upper (R i) + codim (R i) = n*k := by
    rw [add_assoc,dim_add (hr i),← Nat.mul_add,Nat.add_sub_of_le le,mul_comm]
  have eq : ∑ i, (k*k + dim .upper (R i) + codim (R i)) = ∑ _i : ι, n*k :=
    Finset.sum_congr rfl fun i _ => f i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  simp only [Vars,finrank_prod,finrank_pi,finrank_pi_fintype,finrank_matrix,finrank_self,
    Fintype.card_fin,card_slot b hp,fun i => card_slot .upper (hr i),mul_one,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

theorem square (hp : StrictMono P) (hr : ∀ i, StrictMono (R i))
    (e : (∑ i, codim (R i)) = dim b P) :
    finrank ℂ (Vars b P R) = finrank ℂ (Out ι n k) := by
  have h := dimensions b hp hr
  have w : finrank ℂ (ι → Mat n k) = finrank ℂ (Out ι n k) := by
    simp only [Out,finrank_pi,finrank_pi_fintype,finrank_matrix,finrank_self,
      Fintype.card_fin,mul_one,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

end ThreePlane.Compute.LR.Tangent
