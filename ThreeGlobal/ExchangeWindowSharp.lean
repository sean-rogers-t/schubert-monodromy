module

public import ThreeGlobal.ExchangeWindowRead
public import ThreeGlobal.ExchangeRecoverClassify
public import ThreeGlobal.ExchangeClosureOrbits

/-!
# Exact information in bounded tuples of distance labels

Three positions suffice to determine all strict transitive thresholds.
The almost-disjoint configurations then determine alphabet sizes truncated
at the number of letters available to the tuple.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters
open scoped Classical

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)} {L : ℕ}

/-- Attainability of exactly the same matrices of global distance ordinals
at all arities up to L. Tuples may repeat vertices. -/
def SameSupport (L : ℕ) (z : Ω → Ω → ℕ) (w : Ψ → Ψ → ℕ) : Prop :=
  ∀ t ≤ L, ∀ D : Fin t → Fin t → ℕ,
    (∃ f : Fin t → Ω, ∀ i j, z (f i) (f j) = D i j) ↔
    (∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = D i j)

theorem SameSupport.refl (L : ℕ) (z : Ω → Ω → ℕ) : SameSupport L z z :=
  fun _ _ _ => Iff.rfl

theorem SameSupport.symm (s : SameSupport L z w) : SameSupport L w z :=
  fun t le D => (s t le D).symm

theorem SameSupport.transfer (s : SameSupport L z w) {t : ℕ} (le : t ≤ L) (f : Fin t → Ω) :
    ∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = z (f i) (f j) :=
  (s t le _).mp ⟨f,fun _ _ => rfl⟩

/-- The predicate with no additional vertices is the two-point test. -/
private theorem apart_pair (r : ℕ) : Apart z r r 0 ↔ ∃ x y, z x y = r := by
  constructor
  · rintro ⟨x,y,_,eq,_⟩
    exact ⟨x,y,eq⟩
  rintro ⟨x,y,eq⟩
  exact ⟨x,y,Fin.elim0,eq,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

theorem attained (a : Numbering π xs z) (r : ℕ) (le : r ≤ offDiagonal xs) :
    ∃ x y, z x y = r := by
  induction a generalizing r with
  | point one =>
    obtain ⟨x,_⟩ := one
    exact ⟨x,x,(Nat.eq_zero_of_le_zero le).symm⟩
  | @layer _ _ _ _ Λ _ _ _ _ _ _ j e xs w prev lo hi stage ih =>
    change r ≤ j + offDiagonal xs at le
    rcases Nat.eq_zero_or_pos r with rfl|pos
    · obtain ⟨x⟩ := (Numbering.layer prev lo hi stage).tower.full.nonempty
      exact ⟨x,x,((Numbering.layer prev lo hi stage).zero _ _).mpr rfl⟩
    by_cases small : r ≤ j
    · obtain ⟨x,y,_,eq,_⟩ := (apart_first prev e hi pos small 0).mpr (by
        simp only [zero_add,one_mul]
        omega)
      exact ⟨x,y,eq⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
    have hk : 0 < k := by omega
    rw [← apart_pair,apart_older prev e hi hk hk,apart_pair]
    exact ih k (by omega)

private theorem SameSupport.max_le (s : SameSupport L z w) (lo : 2 ≤ L)
    (a : Numbering π xs z) (b : Numbering ρ ys w) : offDiagonal xs ≤ offDiagonal ys := by
  obtain ⟨x,y,hit⟩ := attained a _ le_rfl
  obtain ⟨g,h⟩ := s.transfer lo ![x,y]
  exact ((h 0 1).trans hit).symm.trans_le (b.bound _ _)

theorem SameSupport.offDiagonal_eq (s : SameSupport L z w) (lo : 2 ≤ L)
    (a : Numbering π xs z) (b : Numbering ρ ys w) : offDiagonal xs = offDiagonal ys :=
  le_antisymm (s.max_le lo a b) (s.symm.max_le lo b a)

theorem SameSupport.closed (s : SameSupport L z w) (lo : 3 ≤ L) {r : ℕ}
    (h : Closed w r) : Closed z r := by
  intro x y u xy yu
  obtain ⟨g,hg⟩ := s.transfer lo ![x,y,u]
  exact (hg 0 2).symm.trans_lt (h _ _ _ ((hg 0 1).trans_lt xy) ((hg 1 2).trans_lt yu))

theorem SameSupport.apart (s : SameSupport L z w) {r h t : ℕ} (le : t+2 ≤ L) :
    Apart z h r t → Apart w h r t := by
  rintro ⟨x,y,f,xy,hx,hy,hh⟩
  obtain ⟨g,hg⟩ := s.transfer le (Fin.cons x (Fin.cons y f))
  exact ⟨g 0,g (Fin.succ 0),fun i => g i.succ.succ,(hg _ _).trans xy,
    fun i => (hg _ _).trans (hx i),fun i => (hg _ _).trans (hy i),
    fun i j ne => (hg _ _).trans (hh i j ne)⟩

/-- Run the same decoder on either space using the first space's answers. -/
theorem SameSupport.observes (s : SameSupport L z w) (lo : 3 ≤ L) (n : ℕ) :
    Observes w L (List.range n) (fun i => decide (Closed z (i+1)))
      (fun i r t => decide (Apart z (i+1) (r+1) t)) := by
  constructor
  · intro i hi
    simp only [atIndex,List.getElem?_eq_getElem hi,List.getElem_range,Option.getD_some,
      decide_eq_true_eq]
    exact ⟨s.symm.closed lo,s.closed lo⟩
  intro i hi r hr t ht
  simp only [atIndex,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hr,
    List.getElem_range,Option.getD_some,decide_eq_true_eq]
  exact ⟨s.apart ht,s.symm.apart ht⟩

theorem support_iff (a : Numbering π xs z) (b : Numbering ρ ys w) (lo : 3 ≤ L) :
    SameSupport L z w ↔ truncate L xs = truncate L ys := by
  constructor
  · intro s
    have len := s.offDiagonal_eq (by omega) a b
    exact (recover_eq a ((SameSupport.refl L z).observes lo _) List.length_range).symm.trans
      (recover_eq b (s.observes lo _) (List.length_range.trans len))
  exact fun eq _ le => tuple_iff_of_truncate a b eq le

/-- Unary and empty tuples carry no information for nonempty towers. -/
private theorem tiny_transfer (a : Numbering π xs z) (b : Numbering ρ ys w)
    {t : ℕ} (ht : t ≤ 1) (f : Fin t → Ω) :
    ∃ g : Fin t → Ψ, ∀ i j, w (g i) (g j) = z (f i) (f j) := by
  obtain ⟨y⟩ := b.tower.full.nonempty
  refine ⟨fun _ => y,fun i j => ?_⟩
  have ij : i = j := Fin.ext (by omega)
  exact ((b.zero y y).mpr rfl).trans ((a.zero _ _).mpr (congrArg f ij)).symm

theorem tiny_support (a : Numbering π xs z) (b : Numbering ρ ys w) (small : L ≤ 1) :
    SameSupport L z w := by
  intro t le D
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := tiny_transfer a b (le.trans small) f
    exact ⟨g,fun i j => (hg i j).trans (hf i j)⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := tiny_transfer b a (le.trans small) g
  exact ⟨f,fun i j => (hf i j).trans (hg i j)⟩

private theorem symmetric (a : Numbering π xs z) (x y : Ω) : z x y = z y x := by
  induction a with
  | point => rfl
  | @layer _ _ _ _ _ _ _ _ _ _ _ j e _ _ _ _ _ _ ih =>
    rw [stepNumber,stepNumber]
    by_cases same : (e x).1 = (e y).1
    · rw [ite_eq_left same,ite_eq_left same.symm,exchanges,exchanges]
      exact Finset.card_sdiff_comm ((e x).2.prop.trans (e y).2.prop.symm)
    rw [ite_eq_right same,ite_eq_right (Ne.symm same),ih]

private theorem pair_transfer (a : Numbering π xs z) (b : Numbering ρ ys w)
    (h : offDiagonal xs ≤ offDiagonal ys) (f : Fin 2 → Ω) :
    ∃ g : Fin 2 → Ψ, ∀ i j, w (g i) (g j) = z (f i) (f j) := by
  obtain ⟨x,y,eq⟩ := attained b _ ((a.bound (f 0) (f 1)).trans h)
  refine ⟨![x,y],fun i j => ?_⟩
  by_cases same : i = j
  · subst j
    rw [(a.zero _ _).mpr rfl,(b.zero _ _).mpr rfl]
  fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact eq
    | exact (symmetric b y x).trans (eq.trans (symmetric a _ _))

/-- Two positions see precisely the length of the ordered label list. -/
theorem support_two_iff (a : Numbering π xs z) (b : Numbering ρ ys w) :
    SameSupport 2 z w ↔ offDiagonal xs = offDiagonal ys := by
  refine ⟨fun s => s.offDiagonal_eq le_rfl a b,fun eq t le D => ?_⟩
  rcases lt_or_eq_of_le le with lt|rfl
  · exact tiny_support a b (L := 1) le_rfl t (by omega) D
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := pair_transfer a b eq.le f
    exact ⟨g,fun i j => (hg i j).trans (hf i j)⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := pair_transfer b a eq.ge g
  exact ⟨f,fun i j => (hf i j).trans (hg i j)⟩

/-- Two marked solutions already distinguish a point from every larger
tower. Every nontrivial tower needs at least three positions. -/
theorem action_of_support (a : Numbering π xs z) (b : Numbering ρ ys w)
    (le : max 2 (neededArity xs) ≤ L) (s : SameSupport L z w) :
    ∃ e, SameAction π ρ e := by
  obtain ⟨two,arity⟩ := max_le_iff.mp le
  apply a.tower.same_of_eq b.tower
  by_cases point : xs = []
  · have eq := s.offDiagonal_eq two a b
    subst xs
    cases b with
    | point => rfl
    | @layer _ _ _ _ _ _ _ _ _ _ _ j _ tail _ _ lo =>
      change 0 = j + offDiagonal tail at eq
      omega
  exact eq_of_truncate ((neededArity_le_iff a.tower.parameters L).mp arity)
    ((support_iff a b ((three_le_neededArity a.tower.parameters point).trans arity)).mp s)

/-- Below the threshold there is a different normalized list that passes
the same bounded tests. For an empty list use the two-letter action. -/
theorem short_alternative (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (lt : L < max 2 (neededArity xs)) :
    ∃ ys ≠ xs, (∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) ∧
      (L ≤ 1 ∨ truncate L xs = truncate L ys) := by
  by_cases point : xs = []
  · subst xs
    simp only [neededArity] at lt
    exact ⟨[(2,1)],by simp,by simp,Or.inl (by omega)⟩
  have := three_le_neededArity valid point
  obtain ⟨ys,ne,good,eq⟩ :=
    truncate_alternative valid ((lt_neededArity_iff valid L).mp (by omega))
  exact ⟨ys,ne,good,Or.inr eq⟩

/-- Sharp arity among all numbered towers, including the one-point action. -/
theorem determines_iff (a : Numbering π xs z) (L : ℕ) :
    (∀ (H Ψ : Type) [Group H] (ρ : H →* Perm Ψ) (ys : List (ℕ × ℕ)) (w : Ψ → Ψ → ℕ),
      Numbering ρ ys w → SameSupport L z w → ∃ e, SameAction π ρ e) ↔
    max 2 (neededArity xs) ≤ L := by
  constructor
  · intro unique
    by_contra! lt
    obtain ⟨ys,ne,good,test⟩ := short_alternative a.tower.parameters lt
    obtain ⟨H,Ψ,_,ρ,b⟩ := tower_exists ys good
    obtain ⟨w,c⟩ := b.numbering
    have same : SameSupport L z w := test.elim (tiny_support a c)
      (fun eq _ le => tuple_iff_of_truncate a c eq le)
    obtain ⟨_,u⟩ := unique H Ψ ρ ys w c same
    exact ne (a.tower.unique_of_same b u).symm
  exact fun le _ _ _ _ _ _ b => action_of_support a b le

end ThreePlane.Exchange.Wreath.Local
