module

public import ThreeGlobal.ExchangeThreeMarkCriterion
public import ThreeGlobal.ExchangeThreeMarkUpper
public import ThreeGlobal.ExchangeThree

/-!
# Equilateral triples determine the transformed lower face

At a common third packet, the first intersection projects to a mark
in its quotient. Containment in the upper cut gives a vanishing Hom
test, so it passes to every mark of that size. Transitivity removes
the common third packet. The central triple rank then suffices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {A B C D : Packet ι n L}
    {r t b : VectorZ ι n} {X Y Z U V W : Fiber ar r}

variable [Fintype ι] [CharZero K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t}


private theorem mark_at (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (uv : Edge b U V)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ Z.val))
    (inc : X.val ⊓ Y.val ≤ Z.val ⊔ (f Z).val) :
    U.val ⊓ V.val ≤ Z.val ⊔ (f Z).val := by
  have c := (u.rule Z).cuts.high
  have ha := X.property.1.inf Y.property.1
  apply c.test u.source ha (U.property.1.inf V.property.1)
  · rw [xy.ranks.1,uv.ranks.1,size]
  apply homZero_of_solve (bot_preserved ar) ha c.keep (top_preserved ar) bot_le le_top
    (solves_mixed u.source.free c.keep inc le_rfl)
  rw [rk_bot,sub_zero,rk_top,xy.ranks.1,← xz.symm.ranks.1]
  exact (upper_zero u.source.free Z.property.1 X.property.1 (u.at_edge xz.symm).cuts).1

private theorem mark_move (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (uv : Edge b U V)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ W.val))
    (inc : X.val ⊓ Y.val ≤ Z.val ⊔ (f Z).val) :
    U.val ⊓ V.val ≤ W.val ⊔ (f W).val := by
  obtain ⟨g,hg⟩ := u.source.orbit W Z
  have he := mark_at u xy xz (uv.transport g) (by
    rw [← hg,action_val,action_val,action_val,← map_inf,← map_inf,rk_move]
    rw [← hg] at size
    exact size) inc
  rw [← hg,u.equivariant,action_val,action_val,action_val,action_val,
    ← map_inf,← map_sup] at he
  exact (move g).le_iff_le.mp he

theorem Reduction.triple_test (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge b Y Z)
    (uv : Edge b U V) (uw : Edge b U W) (vw : Edge b V W)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ W.val)) :
    (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val ↔
      (f U).val ⊓ (f V).val = (f U).val ⊓ (f W).val := by
  rw [u.mark_iff xy xz yz,u.mark_iff uv uw vw]
  exact ⟨mark_move u xy xz uv size,mark_move u uv uw xy size.symm⟩

theorem Reduction.triple_fix (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge b Y Z)
    (xw : Edge b X W) (yw : Edge b Y W)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) none = rk (X.val ⊓ Y.val ⊓ W.val) none) :
    (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val ↔
      (f X).val ⊓ (f Y).val = (f X).val ⊓ (f W).val :=
  u.triple_test xy xz yz xy xw yw (u.source.triple_rk xy xz yz xy xw yw size)

end ThreePlane.Exchange
