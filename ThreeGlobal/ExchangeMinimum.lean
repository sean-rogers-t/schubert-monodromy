module

public import ThreeGlobal.ExchangeAction

/-!
# Nearest edges are determined by the center in every balanced problem

The arm estimate used in the ordinary Grassmannian case still applies
to a new rank vector. There is no partition hypothesis on these ranks.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b d t : VectorZ ι n}


structure Problem [Fintype ι] (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r : VectorZ ι n) : Prop where
  free : AlgebraicIndependent K (entries ar)
  zero : euler r (dims ι n - r) = 0

def Edge (b : VectorZ ι n) (X Y : Fiber ar r) : Prop := shift X.val Y.val = b

structure Minimum (ar : ι → Arrows n L) (r b : VectorZ ι n) : Prop where
  pos : 0 < b none
  attains : ∃ X Y : Fiber ar r, Edge b X Y
  least : ∀ X Y : Fiber ar r, X ≠ Y → b none ≤ shift X.val Y.val none

variable {X Y Z W : Fiber ar r}

@[simp] theorem shift_self (H : Packet ι n L) : shift H H = 0 := by
  rw [shift, inf_idem, sub_self]

theorem shift_symm (X Y : Fiber ar r) : shift X.val Y.val = shift Y.val X.val := by
  rw [shift, shift, X.property.2, Y.property.2, inf_comm]

theorem Edge.symm (e : Edge b X Y) : Edge b Y X :=
  (shift_symm Y X).trans e

theorem Edge.transport (e : Edge b X Y) (g : fixing K ar) :
    Edge b (action K ar r g X) (action K ar r g Y) :=
  (shift_move g X.val Y.val).trans e

theorem shift_eq_zero (X Y : Fiber ar r) : shift X.val Y.val = 0 ↔ X = Y := by
  refine ⟨fun h => ?_,fun e => e ▸ shift_self _⟩
  have e := sub_eq_zero.mp h
  have e1 : X.val ⊓ Y.val = X.val := eq_of_rk_le inf_le_left e.le
  have e2 : X.val ⊓ Y.val = Y.val :=
    eq_of_rk_le inf_le_right ((Y.property.2.trans X.property.2.symm).trans e).le
  exact Subtype.ext (e1.symm.trans e2)

theorem Minimum.ne (m : Minimum ar r b) (e : Edge b X Y) : X ≠ Y := by
  rintro rfl
  have h : (0 : VectorZ ι n) = b := (shift_self _).symm.trans e
  exact (ne_of_gt m.pos) (congrFun h.symm none)

theorem Minimum.edge_or_gt (m : Minimum ar r b)
    (g : ∀ X Y : Fiber ar r, shift X.val Y.val none = b none → Edge b X Y)
    (ne : X ≠ Y) : Edge b X Y ∨ b none < shift X.val Y.val none :=
  (m.least _ _ ne).eq_or_lt.imp (fun h => g _ _ h.symm) id

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.orbit (q : Problem K ar r) (X Y : Fiber ar r) :
    ∃ g : fixing K ar, action K ar r g X = Y := transitive q.free q.zero X Y

theorem Problem.finite (q : Problem K ar r) : Finite (Fiber ar r) :=
  (packet_finite q.free q.zero).to_subtype

theorem Problem.squares (q : Problem K ar r) (X Y Z W : Fiber ar r) :
    let d := shift X.val Y.val - shift Z.val W.val
    euler d d ≤ 0 := by
  obtain ⟨g,hg⟩ := q.orbit Z X
  let V := action K ar r g W
  have eq : shift Z.val W.val = shift X.val V.val := by
    rw [← hg]; exact (shift_move g _ _).symm
  dsimp only
  rw [eq]
  have he := pair_zero q.free (X.balanced q.zero) (Y.balanced q.zero)
  have hf := pair_zero q.free (X.balanced q.zero) (V.balanced q.zero)
  have hm := mixed q.free X.property.1 (X.property.1.inf Y.property.1)
    (X.property.1.sup V.property.1) inf_le_left le_sup_left
  have hn := mixed q.free X.property.1 (X.property.1.inf V.property.1)
    (X.property.1.sup Y.property.1) inf_le_left le_sup_left
  simp only [shift, rk_sup, X.property.2, Y.property.2, V.property.2, sub_left, sub_right,
    add_right] at he hf hm hn ⊢
  omega

theorem Problem.gap (q : Problem K ar r) (X Y Z W : Fiber ar r)
    (eq : shift X.val Y.val none = shift Z.val W.val none) :
    shift X.val Y.val = shift Z.val W.val := by
  apply sub_eq_zero.mp
  apply euler_gap _ (q.squares X Y Z W) <;> rw [Pi.sub_apply,eq,sub_self] <;> decide

theorem Problem.separate (q : Problem K ar r) (X Y : Fiber ar r) :
    shift X.val Y.val none = 0 ↔ X = Y := by
  refine ⟨fun e => ?_,fun e => by rw [e,shift_self]; rfl⟩
  exact (shift_eq_zero _ _).mp ((q.gap X Y X X (by rw [shift_self]; exact e)).trans
    (shift_self _))

theorem Problem.minimum (q : Problem K ar r) [Nontrivial (Fiber ar r)] :
    ∃ b, Minimum ar r b := by
  classical
  let := q.finite
  obtain ⟨X,Y,h⟩ := exists_pair_ne (Fiber ar r)
  let s : Set (Fiber ar r × Fiber ar r) := {p | p.1 ≠ p.2}
  let f (p : Fiber ar r × Fiber ar r) := shift p.1.val p.2.val none
  obtain ⟨⟨U,V⟩,ne,hmin⟩ := Set.exists_min_image s f (Set.toFinite s) ⟨(X,Y),h⟩
  have pos : 0 < shift U.val V.val none :=
    lt_of_le_of_ne (shift_nonneg _ _ none) (fun e => ne ((q.separate U V).mp e.symm))
  exact ⟨_,pos,⟨U,V,rfl⟩,fun A B h => hmin (A,B) h⟩

theorem Minimum.center (m : Minimum ar r b) (q : Problem K ar r)
    (e : shift X.val Y.val none = b none) : Edge b X Y := by
  obtain ⟨Z,W,h⟩ := m.attains
  exact (q.gap X Y Z W (by rw [e]; exact congrFun (Eq.symm h) none)).trans h

theorem Minimum.neighbor (m : Minimum ar r b) (q : Problem K ar r) (X : Fiber ar r) :
    ∃ Y, Edge b X Y := by
  obtain ⟨Z,W,h⟩ := m.attains
  obtain ⟨g,hg⟩ := q.orbit Z X
  exact ⟨_,hg ▸ h.transport g⟩

end ThreePlane.Exchange
