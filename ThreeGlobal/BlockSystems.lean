module

public import ThreeGlobal.BlockRational

/-!
# All invariant equivalences of the actual Schubert action

An invariant relation is determined by the set of central dimensions
on which it holds. Its transitivity is decidable mathematically using
only tables on three points and an ideal over a rational function field.
The resulting ordering is exactly refinement of block systems.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

abbrev Galois (K ι : Type) [Field K] (n : ℕ) :=
  Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n

def Invariant (B : Setoid (Points K ι n m a)) : Prop :=
  ∀ (σ : Galois K ι n) (P Q : Points K ι n m a), B.r P Q →
    B.r (geometricAction K n m a σ P) (geometricAction K n m a σ Q)

def encoded (B : Setoid (Points K ι n m a)) : Set ℕ :=
  {t | ∃ P Q, B.r P Q ∧ (profile P Q).1 = t}

variable [Fintype ι]

/-- The entire test on the candidate subset of central dimensions.
The size of the tables is fixed at three, independently of degree. -/
def Admissible (s : Shape a n m) (T : Set ℕ) : Prop :=
  T ⊆ centers s ∧ k ∈ T ∧
  ∀ D : Fin 3 → Fin 3 → Fin (k+1),
    Occurs ℚ n m a (fun i j => (D i j).val) →
    (D 0 1).val ∈ T → (D 1 2).val ∈ T → (D 0 2).val ∈ T

variable [CharZero K] {T : Set ℕ}

theorem triple_test (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (u : T ⊆ centers s) (e : k ∈ T) :
    Admissible s T ↔
      ∀ P Q R : Points K ι n m a,
        (profile P Q).1 ∈ T → (profile Q R).1 ∈ T → (profile P R).1 ∈ T := by
  constructor
  · intro h P Q R
    let p : Fin 3 → Points K ι n m a := ![P,Q,R]
    have hd (i j : Fin 3) : pattern p i j ∈ centers s :=
      (centers_iff K s _).mpr ⟨_,_,rfl⟩
    let D := fun (i j : Fin 3) =>
      (⟨pattern p i j,Nat.lt_succ_of_le (centers_bounds s (hd i j)).2⟩ : Fin (k+1))
    exact h.2.2 D ((rational_test K s _).mpr ⟨p,rfl⟩)
  intro h
  refine ⟨u,e,fun D hD => ?_⟩
  obtain ⟨p,hp⟩ := (rational_test K s _).mp hD
  have hc (i j : Fin 3) : (D i j).val = (profile (p i) (p j)).1 :=
    (congrFun (congrFun hp i) j).symm
  rw [hc,hc,hc]
  exact h _ _ _

variable (s : Shape a n m) {B : Setoid (Points K ι n m a)}

include s in
theorem encoded_iff (h : Invariant B) (P Q : Points K ι n m a) :
    (profile P Q).1 ∈ encoded B ↔ B.r P Q := by
  refine ⟨?_,fun hp => ⟨P,Q,hp,rfl⟩⟩
  rintro ⟨U,V,huv,he⟩
  obtain ⟨σ,rfl,rfl⟩ := (orbit_iff_center s U V P Q).mpr he
  exact h σ U V huv

theorem encoded_admissible (p : ∃ P, Solution (geometricCell K ι n) a m P)
    (h : Invariant B) : Admissible s (encoded B) := by
  have u : encoded B ⊆ centers s := by
    rintro _ ⟨P,Q,_,rfl⟩
    exact (centers_iff K s _).mpr ⟨P,Q,rfl⟩
  obtain ⟨P,hp⟩ := p
  let R : Points K ι n m a := ⟨P,hp⟩
  have e : k ∈ encoded B := ⟨R,R,B.refl R,(first_eq_iff R R).mpr rfl⟩
  rw [triple_test K s u e]
  intro P Q R
  rw [encoded_iff s h,encoded_iff s h,encoded_iff s h]
  exact B.trans

def decode (K : Type) [Field K] [CharZero K] (h : Admissible s T) :
    Setoid (Points K ι n m a) where
  r P Q := (profile P Q).1 ∈ T
  iseqv := by
    refine ⟨fun P => ?_,fun {P Q} hp => ?_,fun {P Q R} => ?_⟩
    · rw [(first_eq_iff P P).mpr rfl]
      exact h.2.1
    · rw [profile, ordinary_swap]
      exact hp
    · exact (triple_test K s h.1 h.2.1).mp h P Q R

theorem decode_invariant (K : Type) [Field K] [CharZero K] (h : Admissible s T) :
    Invariant (decode s K h) := by
  intro σ P Q hPQ
  change (profile _ _).1 ∈ T
  rw [invariant]
  exact hPQ

theorem encoded_decode (K : Type) [Field K] [CharZero K] (h : Admissible s T) :
    encoded (decode s K h) = T := by
  ext t
  constructor
  · rintro ⟨P,Q,hpq,rfl⟩
    exact hpq
  intro ht
  obtain ⟨P,Q,rfl⟩ := (centers_iff K s _).mp (h.1 ht)
  exact ⟨P,Q,ht,rfl⟩

/-- Order by refinement of invariant partitions is inclusion of
admissible subsets of the output of the integer pair test. -/
def blockOrder (p : ∃ P, Solution (geometricCell K ι n) a m P) :
    {B : Setoid (Points K ι n m a) // Invariant B} ≃o
      {T : Set ℕ // Admissible s T} where
  toFun B := ⟨encoded B.val,encoded_admissible s p B.property⟩
  invFun T := ⟨decode s K T.property,decode_invariant s K T.property⟩
  left_inv B := Subtype.ext (Setoid.ext fun P Q => encoded_iff s B.property P Q)
  right_inv T := Subtype.ext (encoded_decode s K T.property)
  map_rel_iff' := by
    intro B C
    change encoded B.val ⊆ encoded C.val ↔ B.val ≤ C.val
    constructor
    · intro h P Q hPQ
      exact (encoded_iff s C.property P Q).mp (h ⟨P,Q,hPQ,rfl⟩)
    rintro h _ ⟨P,Q,hPQ,rfl⟩
    exact ⟨P,Q,h hPQ,rfl⟩

end ThreePlane.Blocks
