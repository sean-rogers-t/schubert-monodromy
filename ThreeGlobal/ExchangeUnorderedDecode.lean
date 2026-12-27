module

public import ThreeGlobal.ExchangeCompress
public import ThreeGlobal.ExchangeUnorderedRead
public import ThreeGlobal.ExchangeUnorderedClassify

/-!
# Decode a multiset of valencies and one valuation

The decoder uses neither the order of its input counts nor the
factorial size of the image. It tries at most four complementary
alphabet sizes for each possible length of the next level.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Equiv Unordered

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {xs ys : List (ℕ × ℕ)} {cs : List ℕ} {v : ℕ}

/-- Decode an arbitrarily ordered list of positive off-diagonal counts
with the exponent of two in the order of the permutation image. -/
def decodeUnordered (cs : List ℕ) (v : ℕ) : Option (List (ℕ × ℕ)) :=
  (Unordered.decode cs).bind (fun ys => compress ys v)

theorem decodeUnordered_eq_some_iff :
    decodeUnordered cs v = some xs ↔
      (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
      cs.Perm (towerCounts xs) ∧ (towerOrder xs).factorization 2 = v := by
  rw [decodeUnordered,Option.bind_eq_some_iff]
  simp only [compress_eq_some_iff]
  constructor
  · rintro ⟨_,eq,hx,rfl,g⟩
    exact ⟨hx,Multiset.coe_eq_coe.mp
      ((decode_correct.mp eq).2.2.trans (expand xs).symm),g⟩
  rintro ⟨hx,eq,g⟩
  exact ⟨_,decode_expanded hx (Multiset.coe_eq_coe.mpr eq),hx,rfl,g⟩

theorem decodeUnordered_eq_none_iff :
    decodeUnordered cs v = none ↔ ¬ ∃ xs, (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
      cs.Perm (towerCounts xs) ∧ (towerOrder xs).factorization 2 = v := by
  simp only [← decodeUnordered_eq_some_iff]
  cases decodeUnordered cs v <;> simp

theorem Tower.decode_unordered (h : Tower π xs) (eq : cs.Perm (towerCounts xs)) :
    decodeUnordered cs ((imageOrder π).factorization 2) = some xs := by
  rw [decodeUnordered_eq_some_iff,h.order]
  exact ⟨h.parameters,eq,rfl⟩

theorem Tower.unordered_twos (a : Tower π xs) (b : Tower ρ ys) :
    (∃ e, SameAction π ρ e) ↔
    (towerCounts xs).Perm (towerCounts ys) ∧
      (imageOrder π).factorization 2 = (imageOrder ρ).factorization 2 := by
  rw [a.full.same_iff_pairs_twos b.full,← Multiset.coe_eq_coe,a.unordered_iff b]

theorem decodeUnordered_eq_none_iff_no_tower :
    decodeUnordered cs v = none ↔
      ¬ ∃ (G Ω : Type) (_ : Group G) (π : G →* Perm Ω) (xs : List (ℕ × ℕ)),
        Tower π xs ∧ cs.Perm (towerCounts xs) ∧ (imageOrder π).factorization 2 = v := by
  rw [decodeUnordered_eq_none_iff]
  constructor
  · rintro no ⟨_,_,_,_,xs,h,eq,g⟩
    exact no ⟨xs,h.parameters,eq,by rwa [h.order] at g⟩
  rintro no ⟨xs,hx,eq,g⟩
  obtain ⟨G,Ω,u,π,h⟩ := tower_exists xs hx
  exact no ⟨G,Ω,u,π,xs,h,eq,by rwa [h.order]⟩

end ThreePlane.Exchange.Wreath
