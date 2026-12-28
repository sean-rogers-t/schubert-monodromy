module

public import ThreeGlobal.ExchangeRowSolve

/-!
# Row certificates for the monodromy permutation action

One positive certificate exhibits a list of all solutions with one row
of distances. One negative certificate forbids any longer list. Their
checking cost depends on the sizes of the supplied identities, but
requires neither an exhaustive enumeration nor a degree oracle.
-/

@[expose] public section
namespace ThreePlane.Compute.Row

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Bridge Encodable

variable {K ι : Type} [Fintype ι] [Encodable ι] {n k m c : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] strictEncodable strictDecidable

/-- A certificate contains data only, including the claimed degree. -/
structure Certificate (n m : ℕ) (a : ι → Fin k → ℕ) where
  d : ℕ
  distances : Fin d → Fin (k+1)
  witness : Code.Yes (system n m a d (some distances))
  bound : Code.No (system n m a (d+1) none)

namespace Certificate

def verify (z : Certificate n m a) : Bool :=
  Code.checkYes (system n m a z.d (some z.distances)) z.witness &&
  Code.checkNo (system n m a (z.d+1) none) z.bound

def histogram (z : Certificate n m a) (b : ℕ) : ℕ :=
  z.d * Fintype.card {q : Fin z.d // (z.distances q).val = b}

def result (z : Certificate n m a) : Answer := answer (decodePairs k z.histogram)

theorem realizes (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    {z : Certificate n m a} (h : z.verify = true) :
    Realizes (geometricCell K ι n) a m (some z.distances) ∧
      genericDegree K n m a = z.d := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  have e := (test_iff K s _ _).mp ((Code.yes_result _).mp ⟨_,p⟩)
  have up := (Code.no_result _).mp ⟨_,q⟩
  refine ⟨e,le_antisymm (Nat.le_of_not_gt (fun lt => up ((threshold K s _).mpr lt))) ?_⟩
  obtain ⟨f,_⟩ := e
  exact (threshold K s _).mp ((test_iff K s _ _).mpr ⟨f,by simp [Fits]⟩)

theorem histogram_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    {z : Certificate n m a} (h : z.verify = true) (b : ℕ) :
    z.histogram b = pairCount K n m a b := by
  obtain ⟨⟨f,hf⟩,e⟩ := realizes K s h
  by_cases hz : z.d = 0
  · rw [pairCount_vanish s K (e.trans hz),histogram]
    exact Nat.mul_eq_zero.mpr (.inl hz)
  let p : Fin z.d := ⟨0,Nat.pos_of_ne_zero hz⟩
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  let : Finite Ω := (geometric_cell_finite K s).1
  let : Fintype Ω := Fintype.ofFinite Ω
  have card : Fintype.card (Fin z.d) = Fintype.card Ω := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact e.symm
  let u : Fin z.d ≃ Ω := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,card⟩)
  rw [pairCount_eq_mul s (f p),e,histogram, ← Nat.card_eq_fintype_card]
  refine congrArg (z.d * ·) (Nat.card_congr (Equiv.subtypeEquiv u ?_))
  intro q
  have d : k - (profile (f p) (f q)).1 = (z.distances q).val := hf p q _ rfl rfl
  rw [← d]
  exact Iff.rfl

theorem sound (s : Shape a n m) {z : Certificate n m a} (h : z.verify = true) :
    z.result = answer (compute s) := by
  rw [result,compute,funext (histogram_eq ℚ s h),funext (count_eq ℚ s)]

end Certificate

def generate (s : Shape a n m) : {z : Certificate n m a // z.verify = true} :=
  let r := row s
  let yes := Code.extractYes (system n m a (degree s) (some r.val)) r.property
  let no := Code.extractNo (system n m a (degree s + 1) none) (Nat.find_spec (stop s))
  ⟨⟨degree s,r.val,yes.val,no.val⟩,Bool.and_eq_true_iff.mpr ⟨yes.property,no.property⟩⟩

theorem complete (s : Shape a n m) : ∃ z : Certificate n m a, z.verify = true :=
  ⟨_,(generate s).property⟩

theorem exact_answer (s : Shape a n m) (A : Answer) :
    (∃ z : Certificate n m a, z.verify = true ∧ z.result = A) ↔
      answer (compute s) = A := by
  constructor
  · rintro ⟨z,h,rfl⟩
    exact (Certificate.sound s h).symm
  intro h
  obtain ⟨z,hz⟩ := complete s
  exact ⟨z,hz,(Certificate.sound s hz).trans h⟩

end ThreePlane.Compute.Row
