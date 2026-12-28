module

public import ThreeGlobal.ExchangeFactorDegree
public import ThreeGlobal.ExchangePrimeTower
public import ThreeGlobal.ExchangeKnownDegree
public import ThreeGlobal.ExchangeWindowSharpFlags

/-!
# Coincident observations at a specified degree

Above two positions a strict factorization follows directly from the
first differing alphabet. For two positions the same criterion holds,
by classifying the possibilities at prime and prime-square degrees.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv

variable {d L : ℕ} {xs ys : List (ℕ × ℕ)}

/-- A list encoding the observable information at each arity.
In the two-point case the pair encodes just the number of symbols. -/
def view (L : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if L ≤ 1 then [] else if L = 2 then [(offDiagonal xs,0)] else truncate L xs

section Numbers

variable {G H Ω Ψ : Type} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {r : Ω → Ω → ℤ} {s : Ψ → Ψ → ℤ}

theorem view_iff (a : Numbering π xs z) (b : Numbering ρ ys w) :
    SameSupport L z w ↔ view L xs = view L ys := by
  unfold view
  by_cases small : L ≤ 1
  · simp [small,tiny_support a b small]
  by_cases two : L = 2
  · subst L
    simp [support_two_iff a b]
  simpa [small,two] using support_iff a b (show 3 ≤ L by omega)

theorem alternative_iff_view (left : ∃ z, OrderedNumbers π xs r z)
    (right : ∃ w, OrderedNumbers ρ ys s w) :
    Indistinguishable L π xs r ρ ys s ↔ xs ≠ ys ∧ view L xs = view L ys := by
  constructor
  · rintro ⟨bad,_,_,a,b,same⟩
    exact ⟨fun eq => bad (a.1.tower.same_of_eq b.1.tower eq),
      (view_iff a.1 b.1).mp same⟩
  rintro ⟨ne,eq⟩
  obtain ⟨z,a⟩ := left
  obtain ⟨w,b⟩ := right
  exact ⟨fun ⟨_,h⟩ => ne (a.1.tower.unique_of_same b.1.tower h),
    z,w,a,b,(view_iff a.1 b.1).mpr eq⟩

end Numbers

def Factor (d L : ℕ) : Prop :=
  if L ≤ 1 then ∃ A B : ℕ, 2 ≤ A ∧ A ≤ B ∧ d = A*B
  else ∃ A B : ℕ, L ≤ A ∧ A < B ∧ d = A*B

/-- No reference to a particular representation of a tower. -/
def Ambiguity (d L : ℕ) : Prop :=
  ∃ xs ys : List (ℕ × ℕ),
    (∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) ∧ (∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) ∧
    towerDegree xs = d ∧ towerDegree ys = d ∧ xs ≠ ys ∧ view L xs = view L ys

theorem Ambiguity.factor (hd : 1 ≤ d) (h : Ambiguity d L) : Factor d L := by
  obtain ⟨xs,ys,x,y,ex,ey,ne,eq⟩ := h
  have basic : ¬(d = 1 ∨ d.Prime) := by
    rintro (one|pr)
    · exact ne ((tower_degree_one x (ex.trans one)).trans (tower_degree_one y (ey.trans one)).symm)
    have sx := tower_prime x (ex.symm ▸ pr)
    have sy := tower_prime y (ey.symm ▸ pr)
    rw [ex] at sx
    rw [ey] at sy
    exact ne (sx.trans sy.symm)
  unfold Factor
  split
  · exact not_not.mp (fun h => basic ((no_factor_iff hd).mp h))
  next large =>
    by_cases two : L = 2
    · subst L
      have same : offDiagonal xs = offDiagonal ys := by simpa [view] using eq
      by_contra no
      obtain ⟨p,hp,sq⟩ := ((no_strict_factor_iff hd).mp no).resolve_left
        (fun h => basic (.inl h)) |>.resolve_left (fun h => basic (.inr h))
      rcases tower_prime_square x hp (ex.trans sq) with rfl | rfl <;>
        rcases tower_prime_square y hp (ey.trans sq) with rfl | rfl <;>
          first | exact ne rfl | simp [offDiagonal] at same
    have tr : truncate L xs = truncate L ys := by simpa [view,large,two] using eq
    rw [← ex]
    exact known_degree_necessary x y tr ne (ex.trans ey.symm) (by omega)

theorem Factor.ambiguous (h : Factor d L) : Ambiguity d L := by
  unfold Factor at h
  split at h
  next small =>
    obtain ⟨A,B,lo,le,rfl⟩ := h
    have pos : 2 ≤ A*B := lo.trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨[(A*B,1)],[(A,1),(B,1)],?_,?_,?_,?_,?_,?_⟩
    all_goals simp [towerDegree,view,small]
    all_goals omega
  next large =>
    obtain ⟨A,B,lo,lt,rfl⟩ := h
    refine ⟨[(A,1),(B,1)],[(B,1),(A,1)],?_,?_,?_,?_,?_,?_⟩
    all_goals simp [towerDegree,view,large,truncate,offDiagonal,Nat.mul_comm,
      min_eq_right lo, min_eq_right (lo.trans lt.le)]
    all_goals omega

theorem ambiguity_iff (hd : 1 ≤ d) : Ambiguity d L ↔ Factor d L :=
  ⟨Ambiguity.factor hd,Factor.ambiguous⟩

end ThreePlane.Exchange.Wreath.Local
