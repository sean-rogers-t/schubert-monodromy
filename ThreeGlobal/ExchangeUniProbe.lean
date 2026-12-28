module

public import ThreeGlobal.ExchangeUniMeet
public import ThreeGlobal.ExchangeCertificates
public import ThreeGlobal.ExchangeFormula

/-!
# Evaluate tests at a common root of a possibly reducible polynomial

An equation can be true at only some roots. If possible, restrict to
those roots before continuing. Otherwise the equation is false at every
remaining root. In both cases a nonconstant modulus is retained.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

variable {σ α E : Type} [Field E] [Algebra (Base T) E]

noncomputable def point (y : σ → Uni T) (z : E) (i : σ) : E := aeval z (readU (y i))

theorem at_point (y : σ → Uni T) (z : E) (p : Term T σ) :
    aeval z (readU (uni y p)) =
      p.eval (algebraMap (Base T) E ∘ params) (point y z) := by
  rw [read_uni,map_poly]
  induction p with
  | lit => rw [Term.eval,Term.eval,map_intCast]
  | par => rw [Term.eval,Term.eval,Function.comp_apply,Polynomial.algebraMap_eq,aeval_C]; rfl
  | var => rfl
  | plus p q ih jh => rw [Term.eval,Term.eval,map_add,ih,jh]
  | times p q ih jh => rw [Term.eval,Term.eval,map_mul,ih,jh]

theorem at_witness {l : List (Term T σ)} {w : Yes l} (ok : checkYes l w = true)
    {z : E} (hz : aeval z (readU w.1) = 0) (p : Term T σ) (hp : p ∈ l) :
    p.eval (algebraMap (Base T) E ∘ params) (point w.2.1 z) = 0 := by
  have full := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  rw [← at_point,(modelU.eq _ _).mp (of_decide_eq_true full i),modelU.mul,map_mul,hz,zero_mul]

def restrictZero (h q : Uni T) : Uni T × Bool :=
  let g := meet h q
  if nonconstant g then (g,true) else (h,false)

def Refines (h : Uni T) (r : Uni T × Bool) (P : E → Prop) : Prop :=
  nonconstant r.1 = true ∧ ∀ z, aeval z (readU r.1) = 0 →
    aeval z (readU h) = 0 ∧ (r.2 = true ↔ P z)

theorem refineZero (h q : Uni T) (hh : nonconstant h = true) :
    Refines h (restrictZero h q) (fun z : E => aeval z (readU q) = 0) := by
  have nz := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp ((nonconstant_iff h).mp hh))
  simp only [restrictZero]
  split
  next yes =>
    refine ⟨yes,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := (meet_iff z h q).mp hz
    exact ⟨a,iff_of_true rfl b⟩
  next no =>
    refine ⟨hh,fun z hz => ⟨hz,iff_of_false Bool.false_ne_true ?_⟩⟩
    have hd : deg (meet h q) = 0 := by
      rw [deg_eq]
      exact Nat.eq_zero_of_not_pos (mt (nonconstant_iff _).mpr no)
    exact fun e => constant_ne z (meet_ne nz q) hd ((meet_iff z h q).mpr ⟨hz,e⟩)

def probe (y : σ → Uni T) : QF T σ → Uni T → Uni T × Bool
  | .truth, h => (h,true)
  | .falsity, h => (h,false)
  | .eq0 a, h => restrictZero h (uni y a)
  | .ne0 a, h =>
    let r := restrictZero h (uni y a)
    (r.1,!r.2)
  | .and p q, h =>
    let r := probe y p h
    if r.2 then probe y q r.1 else r
  | .or p q, h =>
    let r := probe y p h
    if r.2 then r else probe y q r.1

theorem probe_ok (y : σ → Uni T) (p : QF T σ) (h : Uni T) (hh : nonconstant h = true) :
    Refines h (probe y p h) (fun z : E =>
      QF.Holds (algebraMap (Base T) E ∘ params) (point y z) p) := by
  induction p generalizing h with
  | truth => exact ⟨hh,fun _ hz => ⟨hz,iff_of_true rfl trivial⟩⟩
  | falsity => exact ⟨hh,fun _ hz => ⟨hz,iff_of_false Bool.false_ne_true id⟩⟩
  | eq0 a =>
    simpa only [probe,QF.Holds,at_point] using refineZero (E := E) h (uni y a) hh
  | ne0 a =>
    obtain ⟨hd,r⟩ := refineZero (E := E) h (uni y a) hh
    refine ⟨hd,fun z hz => ⟨(r z hz).1,?_⟩⟩
    simp only [probe,Bool.not_eq_true',← Bool.not_eq_true,(r z hz).2,at_point,QF.Holds,ne_eq]

  | and p q ih jh =>
    obtain ⟨d,r⟩ := ih h hh
    simp only [probe]
    split
    next yes =>
      obtain ⟨e,s⟩ := jh _ d
      refine ⟨e,fun z hz => ?_⟩
      obtain ⟨a,b⟩ := s z hz
      exact ⟨(r z a).1,b.trans (and_iff_right ((r z a).2.mp yes)).symm⟩
    next no =>
      refine ⟨d,fun z hz => ⟨(r z hz).1,iff_of_false no ?_⟩⟩
      exact fun g => no ((r z hz).2.mpr g.1)
  | or p q ih jh =>
    obtain ⟨d,r⟩ := ih h hh
    simp only [probe]
    split
    next yes => exact ⟨d,fun z hz => ⟨(r z hz).1,iff_of_true yes (.inl ((r z hz).2.mp yes))⟩⟩
    next no =>
      obtain ⟨e,s⟩ := jh _ d
      refine ⟨e,fun z hz => ?_⟩
      obtain ⟨a,b⟩ := s z hz
      exact ⟨(r z a).1,b.trans (or_iff_right (mt (r z a).2.mpr no)).symm⟩

end ThreePlane.Compute.Code
