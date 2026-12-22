module

public import Schubert.EtaleTestLine
public import Schubert.ForgetLocal

@[expose] public section

/-!
# Vectors over the dual numbers, in intrinsic ambient coordinates

The two projections of the ambient module are linear over the ground
field. Multiplication by ε maps the ordinary value to the first-order
component. These facts hold before making any Grassmannian chart choice.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber TrivSqZeroExt

universe u
variable {K α β : Type u} [Field K]

def pureVec : Space K α β →ₗ[K] Space K[ε] α β where
  toFun := mapAmbient (algebraMap K K[ε])
  map_add' x y := by apply Prod.ext <;> funext i <;> simp [mapAmbient]
  map_smul' c x := by
    apply Prod.ext <;> funext i <;>
      simp [mapAmbient,Algebra.smul_def] <;> exact (Algebra.smul_def _ _).symm

def value : Space K[ε] α β →ₗ[K] Space K α β where
  toFun := mapAmbient (dual K).toRingHom
  map_add' x y := by apply Prod.ext <;> funext i <;> simp [mapAmbient]
  map_smul' _ _ := rfl

def rate : Space K[ε] α β →ₗ[K] Space K α β where
  toFun x := (fun i => snd (x.1 i),fun i => snd (x.2 i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem value_pure (x : Space K α β) : value (pureVec x) = x := rfl

@[simp] theorem rate_pure (x : Space K α β) : rate (pureVec x) = 0 := rfl

@[simp] theorem value_eps (x : Space K[ε] α β) : value ((ε : K[ε]) • x) = 0 := by
  apply Prod.ext <;> funext i <;> simp [value,mapAmbient,smul_eq_mul]

@[simp] theorem rate_eps (x : Space K[ε] α β) : rate ((ε : K[ε]) • x) = value x := by
  have h (u : K[ε]) : snd (ε * u) = fst u := by rw [DualNumber.snd_mul,fst_eps,snd_eps,
    zero_mul,zero_add,one_mul]
  exact Prod.ext (funext fun i => h (x.1 i)) (funext fun i => h (x.2 i))

theorem ext {x y : Space K[ε] α β} (h : value x = value y) (d : rate x = rate y) :
    x = y := by
  apply Prod.ext
  · exact funext fun i => TrivSqZeroExt.ext
      (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.fst d) i)
  · exact funext fun i => TrivSqZeroExt.ext
      (congrFun (congrArg Prod.snd h) i) (congrFun (congrArg Prod.snd d) i)

def pair (x y : Space K α β) : Space K[ε] α β :=
  pureVec x + (ε : K[ε]) • pureVec y

@[simp] theorem value_pair (x y : Space K α β) : value (pair x y) = x := by simp [pair]

@[simp] theorem rate_pair (x y : Space K α β) : rate (pair x y) = y := by simp [pair]

@[simp] theorem pair_eta (x : Space K[ε] α β) : pair (value x) (rate x) = x :=
  ext (value_pair _ _) (rate_pair _ _)

theorem eps_zero (x : Space K[ε] α β) : (ε : K[ε]) • x = 0 ↔ value x = 0 := by
  refine ⟨fun h => ?_,fun h => ext (by simp) (by simp [h])⟩
  have eq := congrArg rate h
  rwa [rate_eps,map_zero] at eq

theorem eps_pure (x : Space K[ε] α β) : (ε : K[ε]) • pureVec (value x) = (ε : K[ε]) • x :=
  ext (by simp) (by simp)

theorem pair_ambient [Fintype α] [Fintype β] (A : Op K α β) (x y : Space K α β) :
    mapEnd (algebraMap K K[ε]) A (pair x y) = pair (A x) (A y) := by
  rw [pair,map_add,map_smul]
  unfold pair
  exact congrArg₂ (· + ·) (mapEnd_apply _ _ _)
    (congrArg ((ε : K[ε]) • ·) (mapEnd_apply _ _ _))

end Schubert.FirstOrder
