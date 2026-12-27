module

public import ThreeGlobal.ExchangeRank
public import ThreeGlobal.ExchangeHom

/-!
# Extremal subrepresentations for a vanishing Euler pairing

The upper object is stored by its inverse image in the ambient space.
It is the smallest simultaneous zero for two pairings. Summing the
weights is legitimate only after proving both inequalities.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R : Packet ι n L} {a c : VectorZ ι n}

/-- Measure a packet by the sum of its vertex ranks. -/
private def size (A : Packet ι n L) := ∑ v, finrank L (A v)

private theorem size_strict {A B : Packet ι n L} (le : A ≤ B) (ne : A ≠ B) :
    size A < size B := by
  have h : ∃ v, A v ≠ B v := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨v,hv⟩ := h
  exact Finset.sum_lt_sum (fun i _ => Submodule.finrank_mono (le i))
    ⟨v,Finset.mem_univ v,Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le v) hv)⟩

theorem greatest_of_sup (p : Packet ι n L → Prop) (init : p ⊥)
    (closed : ∀ U V, p U → p V → p (U ⊔ V)) :
    ∃ U, p U ∧ ∀ V, p V → V ≤ U := by
  classical
  let M := size (⊤ : Packet ι n L)
  let q (k : ℕ) := ∃ A, p A ∧ M - size A = k
  have he : ∃ k, q k := ⟨_,⊥,init,rfl⟩
  obtain ⟨U,hU,hu⟩ := Nat.find_spec he
  refine ⟨U,hU,?_⟩
  intro V hV
  have hm := Nat.find_min' he (show q (M-size (U ⊔ V)) from
    ⟨_,closed U V hU hV,rfl⟩)
  have ht : size (U ⊔ V) ≤ M :=
    Finset.sum_le_sum fun i _ => Submodule.finrank_mono
      (show (U ⊔ V) i ≤ (⊤ : Packet ι n L) i from le_top)
  have heq : U = U ⊔ V := by
    by_contra hn
    have := size_strict le_sup_left hn
    omega
  exact le_sup_right.trans_eq heq.symm

theorem least_of_inf (p : Packet ι n L → Prop) (init : p ⊤)
    (closed : ∀ U V, p U → p V → p (U ⊓ V)) :
    ∃ U, p U ∧ ∀ V, p V → U ≤ V := by
  classical
  let q (k : ℕ) := ∃ A, p A ∧ size A = k
  have he : ∃ k, q k := ⟨_,⊤,init,rfl⟩
  obtain ⟨U,hU,hu⟩ := Nat.find_spec he
  refine ⟨U,hU,?_⟩
  intro V hV
  have hm := Nat.find_min' he (show q (size (U ⊓ V)) from
    ⟨_,closed U V hU hV,rfl⟩)
  have heq : U ⊓ V = U := by
    by_contra hn
    have := size_strict inf_le_left hn
    omega
  exact heq.symm.le.trans inf_le_right

/-- A largest subobject in the zero locus of the first weight. -/
structure Lower (ar : ι → Arrows n L) (H : Packet ι n L) (c : VectorZ ι n)
    (U : Packet ι n L) : Prop where
  keep : preserved ar U
  le : U ≤ H
  zero : euler (rk U) c = 0
  bound : ∀ I, preserved ar I → I ≤ H → 0 ≤ euler (rk I) c
  greatest : ∀ I, preserved ar I → I ≤ H → euler (rk I) c = 0 → I ≤ U

/-- The inverse image of the least quotient-side subobject for a weight. -/
structure Upper (ar : ι → Arrows n L) (H : Packet ι n L) (w : VectorZ ι n)
    (R : Packet ι n L) : Prop where
  keep : preserved ar R
  le : H ≤ R
  zero : euler w (dims ι n - rk R) = 0
  bound : ∀ J, preserved ar J → H ≤ J → 0 ≤ euler w (dims ι n - rk J)
  least : ∀ J, preserved ar J → H ≤ J → euler w (dims ι n - rk J) = 0 → R ≤ J

theorem lower_exists (bound : ∀ I, preserved ar I → I ≤ H → 0 ≤ euler (rk I) c) :
    ∃ U, Lower ar H c U := by
  let p (I : Packet ι n L) := preserved ar I ∧ I ≤ H ∧ euler (rk I) c = 0
  have hp : p ⊥ := ⟨bot_preserved ar, bot_le, by simp⟩
  have hs : ∀ I J, p I → p J → p (I ⊔ J) := by
    rintro I J ⟨hi,li,zi⟩ ⟨hj,lj,zj⟩
    have hk := hi.sup hj
    have lk := sup_le li lj
    refine ⟨hk,lk,?_⟩
    have := rk_mod_left I J c
    have := bound _ (hi.inf hj) (inf_le_left.trans li)
    have := bound _ hk lk
    omega
  obtain ⟨I,⟨hi,li,zi⟩,mx⟩ := greatest_of_sup p hp hs
  exact ⟨I,hi,li,zi,bound,fun J hj lj zj => mx _ ⟨hj,lj,zj⟩⟩

theorem Lower.unique (u : Lower ar H c U) (v : Lower ar H c P) : U = P :=
  le_antisymm (v.greatest _ u.keep u.le u.zero) (u.greatest _ v.keep v.le v.zero)

theorem upper_exists (bound : ∀ I, preserved ar I → H ≤ I → 0 ≤ euler a (dims ι n - rk I)) :
    ∃ U, Upper ar H a U := by
  let p (I : Packet ι n L) := preserved ar I ∧ H ≤ I ∧ euler a (dims ι n - rk I) = 0
  have hp : p ⊤ := ⟨top_preserved ar, le_top, by simp⟩
  have hs : ∀ I J, p I → p J → p (I ⊓ J) := by
    rintro I J ⟨hi,li,zi⟩ ⟨hj,lj,zj⟩
    have hk := hi.inf hj
    have lk := le_inf li lj
    refine ⟨hk,lk,?_⟩
    have := rk_mod_right I J a
    have := bound _ (hi.sup hj) (li.trans le_sup_left)
    have := bound _ hk lk
    omega
  obtain ⟨I,⟨hi,li,zi⟩,mx⟩ := least_of_inf p hp hs
  exact ⟨I,hi,li,zi,bound,fun J hj lj zj => mx _ ⟨hj,lj,zj⟩⟩

theorem Upper.unique (u : Upper ar H a U) (v : Upper ar H a P) : U = P :=
  le_antisymm (u.least _ v.keep v.le v.zero) (v.least _ u.keep u.le u.zero)

/-- Every quotient of U has nonpositive weight. Any nonzero subobject
of H/U has strictly positive weight. -/
theorem Lower.rigid (u : Lower ar H c U) : HomZero ar ⊥ U U H := by
  apply homZero_of_ranks u.keep u.keep bot_le u.le
  intro I J hi hj _ iu uj jh eq
  have ee := congrArg (fun z => euler z c) eq
  rw [sub_left,sub_left,u.zero] at ee
  have := u.bound I hi (iu.trans u.le)
  have := u.bound J hj jh
  exact le_antisymm (u.greatest J hj jh (by omega)) uj

theorem Upper.rigid (u : Upper ar H a R) : HomZero ar H R R ⊤ := by
  apply homZero_of_ranks u.keep u.keep u.le le_top
  intro I J hi hj hiH ir rj _ eq
  have ee := congrArg (fun z => euler a z) eq
  have bi := u.bound I hi hiH
  have bj := u.bound J hj (u.le.trans rj)
  have bz := u.zero
  simp only [sub_right] at ee bi bj bz
  have ri := u.least I hi hiH (by rw [sub_right]; omega)
  rw [le_antisymm ir ri,sub_self] at eq
  exact (eq_of_rk_le rj (sub_eq_zero.mp eq.symm).le).symm

end ThreePlane.Exchange
