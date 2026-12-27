module

public import ThreeGlobal.ExchangeGridBound

/-!
# The rectangle lift at the first comparison of any layer
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t d : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

variable {X Y Z V W : Fiber ar r} {xs : List (ℕ × ℕ)} {z : Fiber ar r → Fiber ar r → ℕ}
    {c : ℕ}

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Problem.same_number (q : Problem K ar r)
    (a : Numbering (action K ar r) xs z) (xy : Edge b X Y) :
    Edge b Z V ↔ z Z V = z X Y := by
  constructor
  · intro h
    exact (a.orbit _ _ _ _).mp (q.orbital b _ _ _ _ h xy)
  intro h
  exact (q.gap Z V X Y (a.constant dist₀_invariant h)).trans xy

theorem Reduction.triangle_at (u : Reduction K ar r b t f)
    (a : OrderedNumbers (action K ar r) xs dist₀ z)
    (cut : Threshold z c) (xy : Edge b X Y) (xc : z X Y = c)
    (xv : z X V = c) (yv : c < z Y V) :
    ∃ Z : Fiber ar r, z X Z = c ∧ z Y Z = c ∧
      (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val := by
  have eq : dist₀ X Y = b none := congrFun xy none
  obtain ⟨R,Z,rz,rx,xz,zv,same⟩ := u.mixed_corner xy
    ((u.source.same_number a.1 xy).mpr (xv.trans xc.symm))
    (by rw [← eq,a.2,xc]; exact yv)
  have lower (U W) : dist₀ U W < b none ↔ z U W < c := by rw [← eq,a.2,xc]
  have upper (U W) : dist₀ U W ≤ b none ↔ z U W ≤ c := by
    rw [← eq,← not_lt,a.2,xc,not_lt]
  have yz := u.near_of_common xy same none
  have rc := ((u.source.same_number a.1 xy).mp rz).trans xc
  refine ⟨Z,le_antisymm ((upper _ _).mp xz) (le_of_not_gt ?_),
    le_antisymm ((upper _ _).mp yz) (le_of_not_gt ?_),same⟩
  · intro lt
    exact rc.not_lt (cut.block _ _ _ ((lower _ _).mp rx) lt)
  intro lt
  exact yv.not_ge (cut.close _ _ _ lt ((upper _ _).mp zv))

end ThreePlane.Exchange
