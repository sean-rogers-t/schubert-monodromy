module

public import Schubert.ParameterDerivative

@[expose] public section

/-!
# Detecting first and second order with two square-zero directions

The mixed term of a square is twice the product of its first derivatives.
The test algebra is K[ε,η]/(ε²,η²), with cube-zero augmentation ideal.
-/

noncomputable section
namespace Schubert.Parameter
open IsLocalRing DualNumber TrivSqZeroExt

variable {k K A B : Type*} [Field k] [Field K] [CommRing A] [CommRing B] [Algebra k A]

abbrev Test (K : Type*) := DualNumber (DualNumber K)

def velocity (φ : A →+* B) (δ : Derivation k A A) : A →+* B[ε] where
  toFun a := (φ a,φ (δ a))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one φ
    · exact (congrArg φ δ.map_one_eq_zero).trans (map_zero φ)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero φ
    · exact (congrArg φ (map_zero δ)).trans (map_zero φ)
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add φ a b
    · exact (congrArg φ (map_add δ _ _)).trans (map_add φ _ _)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ a b
    · change φ (δ (a*b)) = snd ((show B[ε] from (φ a,φ (δ a))) * (show B[ε] from (φ b,φ (δ b))))
      rw [DualNumber.snd_mul,δ.leibniz]
      simp only [smul_eq_mul,map_add,map_mul]
      exact congrArg (φ a * φ (δ b) + ·) (mul_comm _ _)

abbrev eval₂ (φ : A →+* K) (δ : Derivation k A A) := velocity (velocity φ δ) δ

abbrev reduce (K : Type*) [Field K] : Test K →+* K :=
  (fstHom K K K).toRingHom.comp (fstHom K[ε] K[ε] K[ε]).toRingHom

abbrev const (K : Type*) [Field K] : K →+* Test K :=
  (algebraMap K[ε] (Test K)).comp (algebraMap K K[ε])

theorem reduce_const : (reduce K).comp (const K) = RingHom.id _ := RingHom.ext fun _ => rfl

theorem reduce_eval (φ : A →+* K) (δ : Derivation k A A) : (reduce K).comp (eval₂ φ δ) = φ :=
  RingHom.ext fun _ => rfl

theorem eval_constants (φ : A →+* K) (δ : Derivation k A A) :
    (eval₂ φ δ).comp (algebraMap k A) = (const K).comp (φ.comp (algebraMap k A)) := by
  apply RingHom.ext
  intro c
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext
    · rfl
    · change φ (δ (algebraMap k A c)) = 0
      rw [δ.map_algebraMap,map_zero]
  · change velocity φ δ (δ (algebraMap k A c)) = 0
    rw [δ.map_algebraMap,map_zero]

private theorem cube_aux {R : Type*} [CommRing R] (I : Ideal R)
    (van : ∀ r ∈ I, ∀ t ∈ I, ∀ b ∈ I, r*t*b = 0) : I^3 = ⊥ := by
  rw [pow_succ I 2,sq]
  apply bot_unique
  apply Ideal.mul_le.mpr
  intro a ha b hb
  apply Ideal.mem_bot.mpr
  change a ∈ I • I at ha
  refine Submodule.smul_induction_on (p:=fun z => z * b = 0) ha
    (fun r hr t ht => van r hr t ht b hb) ?_
  intro r t hr ht
  rw [add_mul,hr,ht,zero_add]

theorem test_cube : RingHom.ker (reduce K) ^ 3 = ⊥ := by
  apply cube_aux (R:=Test K)
  intro r hr t ht b hb
  change b.fst.fst = 0 at hb
  change r.fst.fst = 0 at hr
  change t.fst.fst = 0 at ht
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp only [fst_mul,DualNumber.snd_mul,fst_add,snd_add,hr,ht,hb,zero_mul,
        mul_zero,add_zero,zero_add,fst_zero,snd_zero]

theorem reduce_unit (x : Test K) (hx : reduce K x ≠ 0) : IsUnit x :=
  Witness.unit_of_reduction (reduce K) (fun a => ⟨const K a,rfl⟩)
    ⟨3,by rw [test_cube,Ideal.zero_eq_bot]⟩ (isUnit_iff_ne_zero.mpr hx)

instance test_local : IsLocalRing (Test K) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : reduce K a = 0
  · exact Or.inr (reduce_unit _ (by rw [map_sub,map_one,h,sub_zero]; exact one_ne_zero))
  · exact Or.inl (reduce_unit _ h)

instance reduce_local : IsLocalHom (reduce K) := ⟨fun _ h => reduce_unit _ h.ne_zero⟩

theorem square_nonzero [CharZero K] (φ : A →+* K) (δ : Derivation k A A)
    (a : A) (ha : φ a = 0) (hd : φ (δ a) ≠ 0) : (eval₂ φ δ a) ^ 2 ≠ 0 := by
  intro h
  rw [sq] at h
  have eq := congrArg (fun t : Test K => t.snd.snd) h
  let v := eval₂ φ δ a
  change (v*v).snd.snd = 0 at eq
  have zv : v.fst.fst = 0 := ha
  have d₁ : v.fst.snd = φ (δ a) := rfl
  have d₂ : v.snd.fst = φ (δ a) := rfl
  rw [DualNumber.snd_mul,snd_add,DualNumber.snd_mul,DualNumber.snd_mul,zv,d₁,d₂,zero_mul,mul_zero,
    zero_add,add_zero,← two_mul] at eq
  exact (mul_ne_zero two_ne_zero (mul_ne_zero hd hd)) eq

end Schubert.Parameter
