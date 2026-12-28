module

public import ThreeGlobal.ExchangeCertificates
public import ThreeGlobal.ExchangeCompressed
public import ThreeGlobal.ExchangeTrial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Nat.Find

/-!
# An executable decision procedure over independent parameters

Test the two kinds of certificates at each natural number, interpreting
that number in each coding. Stopping uses a proof in Prop, no degree
bound, oracle, sampled parameter values or supplied certificate.
-/

@[expose] public section
namespace ThreePlane.Compute

namespace Search
variable {A B : Type} [Encodable A] [Encodable B]

def accepts (f : A → Bool) (n : ℕ) : Bool := (Encodable.decode (α := A) n).any f

theorem exists_accepts (f : A → Bool) : (∃ n, accepts f n = true) ↔ ∃ a, f a = true := by
  constructor
  · rintro ⟨n, hn⟩
    unfold accepts at hn
    cases h : Encodable.decode (α := A) n with
    | none => simp [h] at hn
    | some a => exact ⟨a, by simpa [h] using hn⟩
  · rintro ⟨a,ha⟩
    exact ⟨Encodable.encode a, by simp [accepts, Encodable.encodek, ha]⟩

def hit (f : A → Bool) (g : B → Bool) (n : ℕ) : Bool := accepts f n || accepts g n

theorem eventually {P : Prop} {f : A → Bool} {g : B → Bool}
    (yes : (∃ a, f a = true) ↔ P) (no : (∃ b, g b = true) ↔ ¬P) :
    ∃ n, hit f g n = true := by
  simp only [hit, Bool.or_eq_true, exists_or, exists_accepts, yes, no, em]

/-- Keep the stopping measure in Prop. The implementation takes a tail
step, rather than invoking a higher-order recursive function at each code. -/
def scan (p : ℕ → Bool) (h : ∃ n, p n = true) (k : ℕ) (hk : k ≤ Nat.find h) :
    {n // p n = true} :=
  if hp : p k = true then ⟨k,hp⟩
  else scan p h (k+1) (by
    have : k ≠ Nat.find h := fun e => hp (e.symm ▸ Nat.find_spec h)
    omega)
termination_by Nat.find h - k
decreasing_by
  have : k ≠ Nat.find h := fun e => hp (e.symm ▸ Nat.find_spec h)
  omega

def race (f : A → Bool) (g : B → Bool) (h : ∃ n, hit f g n = true) : Bool :=
  accepts f (scan (hit f g) h 0 (Nat.zero_le _)).val

theorem race_iff {P : Prop} {f : A → Bool} {g : B → Bool}
    (yes : (∃ a, f a = true) ↔ P) (no : (∃ b, g b = true) ↔ ¬P)
    (h : ∃ n, hit f g n = true) : race f g h = true ↔ P := by
  refine ⟨fun he => yes.mp ((exists_accepts f).mp ⟨_, he⟩), fun hp => ?_⟩
  exact (Bool.or_eq_true_iff.mp (scan (hit f g) h 0 (Nat.zero_le _)).property).resolve_right
    (fun hn => no.mp ((exists_accepts g).mp ⟨_,hn⟩) hp)

end Search

variable {T σ E : Type} [DecidableEq T] [Encodable T] [Fintype σ] [DecidableEq σ]
    [Encodable σ]

namespace Code

theorem halts (p : List (Term T σ)) :
    ∃ n, Search.hit (checkYes p) (checkNo p) n = true :=
  Search.eventually (yes_iff (AlgebraicClosure (Base T)) p)
    (no_iff (AlgebraicClosure (Base T)) p)

/-- Cheap first trials avoid waiting for large encodings of trivial
witnesses. Their failure is never interpreted as a negative answer. -/
def trial (p : List (Term T σ)) (z : ℤ) : Yes p :=
  (Raw.var (RF.ops T) (), fun _ => Raw.con ((RF.ops T).num z), fun _ => [])

def solve (p : List (Term T σ)) : Bool :=
  checkYes p (trial p 1) || checkYes p (trial p 0) ||
    (!checkNo p (fun _ => Raw.con ((RF.ops T).num 1)) &&
      Search.race (checkYes p) (checkNo p) (halts p))

theorem solve_iff [Field E] [IsAlgClosed E] (p : List (Term T σ)) (x : T → E)
    (h : AlgebraicIndependent ℤ x) : solve p = true ↔ Sat x p := by
  let j : Base T →+* E := IsFractionRing.lift
    (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) h
  let : Algebra (Base T) E := j.toAlgebra
  have hx : algebraMap (Base T) E ∘ params = x := by
    funext i
    change j (algebraMap (MvPolynomial T ℤ) (Base T) (MvPolynomial.X i)) = x i
    exact (IsFractionRing.lift_algebraMap (K := Base T)
      (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) h _).trans (MvPolynomial.aeval_X x i)
  have yes : (∃ w, checkYes p w = true) ↔ Sat x p := by rw [yes_iff E p,hx]
  have no : (∃ w, checkNo p w = true) ↔ ¬ Sat x p := by rw [no_iff E p,hx]
  simp only [solve, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Search.race_iff yes no]
  constructor
  · rintro ((h₁ | h₀) | ⟨_,h'⟩)
    · exact yes.mp ⟨_,h₁⟩
    · exact yes.mp ⟨_,h₀⟩
    · exact h'
  exact fun hs => Or.inr ⟨fun hn => no.mp ⟨_,hn⟩ hs,hs⟩

end Code

def QF.solve (p : QF T σ) : Bool :=
  p.check (fun _ => Raw.con 1) || p.compactSystems.any Code.solve

theorem QF.solve_iff [Field E] [IsAlgClosed E] (p : QF T σ) (x : T → E)
    (h : AlgebraicIndependent ℤ x) : p.solve = true ↔ ∃ y, Holds x y p := by
  simp only [solve, Bool.or_eq_true, check_iff x h, List.any_eq_true,
    fun t => Code.solve_iff t x h, compactSystems_iff]
  exact or_iff_right_of_imp (fun t => ⟨_,t⟩)

end ThreePlane.Compute
