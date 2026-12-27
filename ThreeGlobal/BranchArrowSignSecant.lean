module

public import ThreeGlobal.BranchArrowSignJet

/-!
# The two evaluations and the normalized secant of a pair of points

The local algebra consists of pairs congruent modulo a nonzero scalar
in the maximal ideal. Its two projections are jointly injective and its
map to the dual numbers at the residue records the normalized difference.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

def secants (K : Type) [Field K] [Algebra K R] (t : R) : Subalgebra K (R × R) where
  carrier := {p | t ∣ p.2 - p.1}
  add_mem' := by
    intro x y hx hy
    change t ∣ x.2 + y.2 - (x.1+y.1)
    rw [add_sub_add_comm]
    exact dvd_add hx hy
  mul_mem' := by
    intro x y hx hy
    change t ∣ x.2*y.2 - x.1*y.1
    rw [show x.2*y.2 - x.1*y.1 = x.1*(y.2-y.1)+(x.2-x.1)*y.2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _)
  algebraMap_mem' x := by
    change t ∣ algebraMap K R x - algebraMap K R x
    rw [sub_self]
    exact dvd_zero t

abbrev Sec (K : Type) [Field K] [Algebra K R] (t : R) := ↥(secants K t)

namespace Sec

variable {t : R} (ρ : R →ₐ[K] E)

def left (K : Type) [Field K] [Algebra K R] (t : R) : Sec K t →ₐ[K] R :=
  (AlgHom.fst K R R).comp (secants K t).val

def right (K : Type) [Field K] [Algebra K R] (t : R) : Sec K t →ₐ[K] R :=
  (AlgHom.snd K R R).comp (secants K t).val

theorem ext {x y : Sec K t} (h : left K t x = left K t y)
    (k : right K t x = right K t y) : x = y := Subtype.ext (Prod.ext h k)

def slope (x : Sec K t) : R := Classical.choose (show t ∣ x.val.2 - x.val.1 from x.property)

theorem eq (x : Sec K t) : right K t x - left K t x = t * slope x :=
  Classical.choose_spec (show t ∣ x.val.2 - x.val.1 from x.property)

theorem same (hr : ρ t = 0) (x : Sec K t) : ρ (right K t x) = ρ (left K t x) := by
  apply sub_eq_zero.mp
  rw [← map_sub, eq, map_mul, hr, zero_mul]

theorem isLocal [IsLocalHom ρ] (hr : ρ t = 0) :
    IsLocalHom (ρ.comp (left K t)) := by
  constructor
  intro x hx
  have hy : IsUnit (ρ (right K t x)) := by rw [same ρ hr]; exact hx
  obtain ⟨a,ha⟩ := (isUnit_map_iff ρ (left K t x)).mp hx
  obtain ⟨b,hb⟩ := (isUnit_map_iff ρ (right K t x)).mp hy
  have unit : t ∣ (↑b⁻¹ : R) - (↑a⁻¹ : R) := by
    have h : t ∣ (↑b : R) - ↑a := by rw [ha,hb]; exact x.property
    have hc : (↑b⁻¹ : R) - (↑a⁻¹ : R) =
        -((↑b⁻¹ : R) * (↑b - ↑a) * (↑a⁻¹ : R)) := by
      rw [mul_sub, sub_mul, b.inv_mul, one_mul, mul_assoc, a.mul_inv, mul_one]
      abel
    rw [hc]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  let y : Sec K t := ⟨(↑a⁻¹,↑b⁻¹),unit⟩
  apply IsUnit.of_mul_eq_one y
  apply ext
  · rw [map_mul, map_one, ← ha]
    exact a.mul_inv
  rw [map_mul,map_one, ← hb]
  exact b.mul_inv

def constant (K : Type) [Field K] [Algebra K R] (t : R) : R →ₐ[K] Sec K t where
  toFun x := ⟨(x,x),show t ∣ x-x by rw [sub_self]; exact dvd_zero t⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [IsDomain R]

theorem slope_eq (ht : t ≠ 0) {x : Sec K t} {z : R}
    (h : right K t x - left K t x = t*z) : slope x = z :=
  mul_left_cancel₀ ht ((eq x).symm.trans h)

theorem slope_const (ht : t ≠ 0) (z : R) : slope (constant K t z) = 0 :=
  slope_eq ht (by change z-z = t*0; rw [sub_self, mul_zero])

def jet (ht : t ≠ 0) (hr : ρ t = 0) : Sec K t →ₐ[K] Dual E where
  toFun x := ⟨ρ (left K t x), ρ (slope x)⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero (ρ.comp (left K t))
    change ρ (slope (0 : Sec K t)) = 0
    rw [show (0 : Sec K t) = constant K t 0 from rfl, slope_const ht, map_zero]
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one (ρ.comp (left K t))
    change ρ (slope (1 : Sec K t)) = 0
    rw [show (1 : Sec K t) = constant K t 1 from rfl, slope_const ht, map_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (ρ.comp (left K t)) x y
    have e : slope (x+y) = slope x + slope y := slope_eq ht (by
      rw [map_add, map_add, add_sub_add_comm, eq, eq, mul_add])
    exact (congrArg ρ e).trans (map_add ρ _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (ρ.comp (left K t)) x y
    have e : slope (x*y) = left K t x * slope y + slope x * right K t y := slope_eq ht (by
      rw [map_mul, map_mul, mul_add, mul_left_comm _ (left K t x), ← eq, ← mul_assoc t,
        ← eq]
      ring)
    change ρ (slope (x*y)) = ρ (left K t x) * ρ (slope y) + ρ (slope x) * ρ (left K t y)
    rw [e,map_add,map_mul,map_mul,same ρ hr]
  commutes' x := by
    apply TrivSqZeroExt.ext
    · exact (ρ.comp (left K t)).commutes x
    change ρ (slope (constant K t (algebraMap K R x))) = 0
    rw [slope_const ht, map_zero]

end Sec

end Branch

end ThreePlane.Exchange
