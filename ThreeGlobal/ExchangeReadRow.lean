module

public import ThreeGlobal.ExchangeUniInspect
public import ThreeGlobal.ExchangeRowCertificate

/-!
# Monodromy from two ordinary degree witnesses

The inputs say nothing about distances. Compute them all at a single
root of the positive certificate, then use the ordered-pair identities.
-/

@[expose] public section
namespace ThreePlane.Compute.Row

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Bridge Encodable

variable {K ι : Type} [Fintype ι] [Encodable ι] {n k m c : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] strictEncodable strictDecidable

/-- A query compares the q-th solution to the first. At d = 0
there are no such queries and no privileged plane. -/
def anchor (q : Fin c) : Fin c := ⟨0, lt_of_le_of_lt (Nat.zero_le _) q.isLt⟩

def query (T : Type) (n k c : ℕ) (i : Fin c × Fin (k+1)) : QF T (Vars n k c) :=
  distance T n (some (fun _ => i.2)) (anchor i.1) i.1

def pick (v : Fin (k+1) → Bool) : Fin (k+1) :=
  ((sortedUniv (Fin (k+1))).find? v).getD 0

theorem pick_iff {v : Fin (k+1) → Bool} {b : ℕ} (hb : b ≤ k)
    (h : ∀ j, v j = true ↔ b = j.val) :
    b = (pick v).val := by
  let j : Fin (k+1) := ⟨b,Nat.lt_succ_of_le hb⟩
  have ok := List.find?_isSome.mpr ⟨j,mem_sortedUniv j,(h _).mpr (rfl : b = j.val)⟩
  unfold pick
  rw [← Option.some_get ok,Option.getD_some]
  exact (h _).mp (List.find?_some (Option.some_get ok).symm)

def readRow (w : Code.Yes (system n m a c none)) : Fin c → Fin (k+1) :=
  let v := Code.inspect (f := formula n m a c none) w (query _ n k c)
  fun q => pick fun j => v (q,j)

theorem readRow_holds {E : Type} [Field E] [IsAlgClosed E] (hn : n = k+m)
    (x : ↥(strictIndices ι n) → E) (hx : AlgebraicIndependent ℤ x)
    (w : Code.Yes (system n m a c none))
    (ok : Code.checkYes (system n m a c none) w = true) :
    Realizes (PairSystem.flagFrame x) a m (some (readRow (a := a) (m := m) w)) := by
  apply (formula_iff hn x _).mp
  obtain ⟨y,hy,hr⟩ := Code.inspect_point x hx (recognized n m a c none) ok (query _ n k c)
  obtain ⟨sol,sep⟩ := (holds_formula hn x y none).mp hy
  refine ⟨y,(holds_formula hn x y _).mpr ⟨sol,?_⟩⟩
  intro p q
  refine ⟨(sep p q).1,?_⟩
  rintro d e hp
  obtain rfl := Option.some.inj e
  have ep : p = anchor q := Fin.ext hp
  subst p
  apply pick_iff (Nat.sub_le _ _)
  intro j
  rw [hr (q,j)]
  exact (distance_iff x y (some fun _ => j) (anchor q) q (sol _).1 (sol _).1).trans
    ⟨fun h => h _ rfl rfl,by
      intro h d hd _
      obtain rfl := Option.some.inj hd
      exact h⟩

private theorem independent {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

set_option maxHeartbeats 600000 in
theorem readRow_test (K : Type) [Field K] [CharZero K] (s : Shape a n m) (w : Code.Yes (system n m a c none))
    (ok : Code.checkYes (system n m a c none) w = true) :
    test n m a c (some (readRow (a := a) (m := m) w)) = true := by
  rw [test_iff K s]
  exact readRow_holds s.size _ (independent
    (E := Generic K ι n) (cellVariables_independent K ι n)) w ok

end ThreePlane.Compute.Row
