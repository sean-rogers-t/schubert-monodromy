module

public import ThreeGlobal.ExchangeSparse
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Total codes for rational functions

Every pair of polynomial codes denotes a rational function. A proposed
zero denominator is interpreted as one, so even malformed candidates
cannot masquerade as genuine identities by multiplication by zero.
-/
@[expose] public section
namespace ThreePlane.Compute

namespace Fractions

variable {A R : Type} [CommRing R] [IsDomain R]
variable (o : Ops A)

def den (a : A) : A := if o.eq a (o.num 0) then o.num 1 else a
def embed (a : A) : A × A := (a, o.num 1)
def ops : Ops (A × A) where
  num z := embed o (o.num z)
  add x y := (o.add (o.mul x.1 (den o y.2)) (o.mul (den o x.2) y.1),
    o.mul (den o x.2) (den o y.2))
  mul x y := (o.mul x.1 y.1, o.mul (den o x.2) (den o y.2))
  eq x y := o.eq (o.mul x.1 (den o y.2)) (o.mul y.1 (den o x.2))

noncomputable section
variable (v : A → R)
def read (x : A × A) : FractionRing R :=
  algebraMap R _ (v x.1) / algebraMap R _ (v (den o x.2))

variable {o v} (M : Models o v)
include M

theorem den_ne (a : A) : v (den o a) ≠ 0 := by
  unfold den
  split
  · simp [M.num]
  next h => simpa [M.eq, M.num] using h

theorem map_den_ne (a : A) : algebraMap R (FractionRing R) (v (den o a)) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (den_ne M _)

omit [IsDomain R] in
theorem den_eq {a : A} (h : v a ≠ 0) : den o a = a := by
  simp [den, M.eq, M.num, h]

theorem den_mul (a b : A) :
    den o (o.mul (den o a) (den o b)) = o.mul (den o a) (den o b) :=
  den_eq M (by rw [M.mul]; exact mul_ne_zero (den_ne M _) (den_ne M _))

theorem read_embed (a : A) : read o v (embed o a) = algebraMap R _ (v a) := by
  simp [read, embed, den_eq M (show v (o.num 1) ≠ 0 by simp [M.num]), M.num]

theorem model : Models (ops o) (read o v) := by
  refine ⟨fun z => ?_, fun z => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z
    obtain ⟨a,rfl⟩ := M.onto x
    obtain ⟨b,rfl⟩ := M.onto y
    exact ⟨(a,b), by simp only [read, den_eq M (nonZeroDivisors.ne_zero hy)]⟩
  · change read o v (embed o (o.num z)) = _
    rw [read_embed M, M.num, map_intCast]
  · simp only [ops, read, den_mul M, M.add, M.mul, map_add, map_mul]
    exact (div_add_div _ _ (map_den_ne M _) (map_den_ne M _)).symm
  · simp only [ops, read, den_mul M, M.mul, map_mul]
    exact (div_mul_div_comm ..).symm
  · simp only [ops, read, M.eq, M.mul, div_eq_div_iff (map_den_ne M _) (map_den_ne M _),
      ← map_mul, (IsFractionRing.injective R (FractionRing R)).eq_iff]

end
end Fractions

abbrev RF (T : Type) := Raw T ℤ × Raw T ℤ
abbrev Base (T : Type) := FractionRing (MvPolynomial T ℤ)

namespace RF
variable {T : Type} [DecidableEq T]
def ops (T : Type) [DecidableEq T] : Ops (RF T) := Fractions.ops (Raw.ops integers T)
def param (i : T) : RF T := Fractions.embed (Raw.ops integers T) (Raw.var integers i)
noncomputable def read : RF T → Base T := Fractions.read (Raw.ops integers T) (Raw.read id)
theorem model : Models (ops T) read := Fractions.model (Raw.model integers_model)
theorem read_param (i : T) :
    read (param i) = algebraMap (MvPolynomial T ℤ) _ (MvPolynomial.X i) := by
  unfold read param
  rw [Fractions.read_embed (Raw.model integers_model), Raw.read_var integers_model]

end RF
end ThreePlane.Compute
