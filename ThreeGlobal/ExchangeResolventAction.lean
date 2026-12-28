module

public import ThreeGlobal.ExchangeSchubertEquation
public import ThreeGlobal.ExchangeRootIrreducible

/-!
# Irreducible equations realizing the permutation action

The absolute Galois group of the original flag function field acts
on the roots. The image in these coordinates has exactly the tower
computed from the partitions. Degree zero is a nonzero constant.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Compute.Resolvent

open ThreePlane.Duality ThreePlane.Frame ThreePlane.Place ThreePlane.Bridge ThreePlane.Exchange
open ThreePlane.Exchange.Wreath ThreePlane.Compute.Normal

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

variable (K : Type) [Field K] [CharZero K]

theorem transitive (s : Shape a n m) (z w : ↥(zeros K n m a)) :
    ∃ g : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n, g z.val = w.val := by
  obtain ⟨x,rfl⟩ := (rootEquiv K s).surjective z
  obtain ⟨y,rfl⟩ := (rootEquiv K s).surjective w
  let P := tupleEquiv K s x
  let Q := tupleEquiv K s y
  obtain ⟨g,hg⟩ := global_transitive_all s ⟨P.val,P.property⟩ P Q
  have e : tupleAction K n m a g x = y :=
    (tupleEquiv K s).injective ((tupleEquiv_action K s g x).trans hg)
  exact ⟨g,by rw [← equivariant K s,e]⟩

theorem irreducible (s : Shape a n m) (pos : 0 < genericDegree K n m a) :
    Irreducible (overFlags K n m a) :=
  irreducible_of_transitive (overFlags K n m a)
    (pos.trans_eq (overFlags_spec K s).2.1.symm) (roots_card K s) (transitive K s)

theorem tower_iff (s : Shape a n m) (xs : List (ℕ × ℕ)) :
    Tower (rootAction K s) xs ↔ Tower (geometricAction K n m a) xs :=
  ⟨fun h => h.transfer (geometric K s).symm,fun h => h.transfer (geometric K s)⟩

theorem positive {l : List (List ℕ)} (v : ValidInput k m l)
    (d : ℕ) (xs : List (ℕ × ℕ)) :
    classify k m l = .positive d xs ↔
      Irreducible (overFlags K (k+m) m (rows k l)) ∧
      (overFlags K (k+m) m (rows k l)).natDegree = d ∧
      Tower (rootAction K ((validInput_iff ..).mp v).2) xs := by
  let s := ((validInput_iff ..).mp v).2
  rw [classify_positive K,tower_iff,(overFlags_spec K s).2.1]
  constructor
  · rintro ⟨_,pos,eq,t,_⟩
    exact ⟨irreducible K s (pos.trans_eq eq.symm),eq,t⟩
  rintro ⟨_,eq,t⟩
  have e := eq.symm.trans t.card_of_counts
  exact ⟨v,by omega,eq,t,(incidence_tower_iff K s).mpr t⟩

theorem zero {l : List (List ℕ)} (v : ValidInput k m l) :
    classify k m l = .zero ↔
      (overFlags K (k+m) m (rows k l)).natDegree = 0 := by
  rw [classify_zero K,(overFlags_spec K ((validInput_iff ..).mp v).2).2.1,and_iff_right v]

end ThreePlane.Compute.Resolvent
