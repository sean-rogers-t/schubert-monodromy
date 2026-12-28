module

public import ThreeGlobal.ExchangeSieve

/-! A finite Boolean locus lies among roots of nonzero atoms.
Compute a covering polynomial and then restrict the root count to
the full formula. No irreducible factorization is required. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial QF

variable {T σ E : Type} [DecidableEq T] [Field E] [Algebra (Base T) E]

def safe (p : Uni T) :=
  if zero p then (Raw.ops (RF.ops T) Unit).num 1 else p

def envelope (y : σ → Uni T) : QF T σ → Uni T
  | .truth | .falsity => (Raw.ops (RF.ops T) Unit).num 1
  | .eq0 a | .ne0 a => safe (uni y a)
  | .and p q | .or p q => (Raw.ops (RF.ops T) Unit).mul (envelope y p) (envelope y q)

theorem safe_ne (p : Uni T) : readU (safe p) ≠ 0 := by
  unfold safe
  split
  · rw [modelU.num,Int.cast_one]
    exact one_ne_zero
  next h => exact mt (zero_iff p).mpr h

theorem envelope_ne (y : σ → Uni T) (p : QF T σ) : readU (envelope y p) ≠ 0 := by
  induction p with
  | truth | falsity => rw [envelope,modelU.num,Int.cast_one]; exact one_ne_zero
  | eq0 | ne0 => exact safe_ne _
  | and p q ih jh | or p q ih jh => rw [envelope,modelU.mul]; exact mul_ne_zero ih jh

theorem safe_away (p : Uni T) (z w : E) (hz : aeval z (readU (safe p)) ≠ 0)
    (hw : aeval w (readU (safe p)) ≠ 0) :
    aeval z (readU p) = 0 ↔ aeval w (readU p) = 0 := by
  unfold safe at hz hw
  by_cases h : zero p = true
  · simp [(zero_iff p).mp h]
  rw [ite_eq_right h] at hz hw
  exact iff_of_false hz hw

theorem envelope_away (y : σ → Uni T) (p : QF T σ) (z w : E)
    (hz : aeval z (readU (envelope y p)) ≠ 0)
    (hw : aeval w (readU (envelope y p)) ≠ 0) :
    z ∈ locus E y p ↔ w ∈ locus E y p := by
  induction p with
  | truth | falsity => exact Iff.rfl
  | eq0 a | ne0 a =>
    have e := safe_away (uni y a) z w hz hw
    first | simpa only [locus,Set.mem_ofPred_eq,Holds,at_point] using e
          | simpa only [locus,Set.mem_ofPred_eq,Holds,ne_eq,at_point] using not_congr e
  | and p q ih jh | or p q ih jh =>
    rw [envelope,modelU.mul,map_mul,mul_ne_zero_iff] at hz hw
    first | exact and_congr (ih hz.1 hw.1) (jh hz.2 hw.2)
          | exact or_congr (ih hz.1 hw.1) (jh hz.2 hw.2)

theorem envelope_covers [Infinite E] (y : σ → Uni T) (p : QF T σ)
    (fin : (locus E y p).Finite) (roots : (RootsAt E (envelope y p)).Finite) :
    locus E y p ⊆ RootsAt E (envelope y p) := by
  obtain ⟨w,_,outside⟩ := Set.infinite_univ.exists_notMem_finite (fin.union roots)
  intro z hz
  by_contra h
  exact outside (.inl ((envelope_away y p z w h (fun e => outside (.inr e))).mp hz))

end ThreePlane.Compute.Code
