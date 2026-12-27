module

public import ThreeGlobal.RankObstructionBase
public import ThreeGlobal.ExchangeHom

/-!
# Weight-zero subobjects and stable intervals of a diagonal block

A stable interval is a cover in the lattice of weight-zero subobjects.
It suffices to record whether some stable interval has one of the
specified dimensions. No ordering of composition factors is used.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

abbrev Weight (ι : Type) (n : ℕ) := VectorZ ι n →+ ℤ

structure Semistable (w : Weight ι n) (M : Family a L) : Prop where
  nonneg : ∀ I, keeps M I → 0 ≤ w (ranks I)
  zero : w (ranks (⊤ : Subspaces a L)) = 0

structure Cut (w : Weight ι n) (M : Family a L) (I : Subspaces a L) : Prop where
  keep : keeps M I
  zero : w (ranks I) = 0

structure Simple (w : Weight ι n) (M : Family a L) (A B : Subspaces a L) : Prop where
  low : Cut w M A
  high : Cut w M B
  lt : A < B
  cover : ∀ J, Cut w M J → A ≤ J → J ≤ B → J = A ∨ J = B

def Quiet (w : Weight ι n) (D : Set (VectorZ ι n)) (M : Family a L)
    (A B : Subspaces a L) : Prop :=
  ∀ U V, A ≤ U → V ≤ B → Simple w M U V → ranks V - ranks U ∉ D

variable {w : Weight ι n} {D : Set (VectorZ ι n)}
  {M : Family a L} {A B C E : Subspaces a L}

theorem keeps_inf (h : keeps M A) (g : keeps M B) : keeps M (A ⊓ B) :=
  fun e x hx => ⟨h e x hx.1,g e x hx.2⟩

theorem keeps_sup (h : keeps M A) (g : keeps M B) : keeps M (A ⊔ B) := by
  intro e x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Matrix.mulVec_add]
  exact Submodule.mem_sup.mpr ⟨_,h e _ hy,_,g e _ hz,rfl⟩

theorem keeps_bot (M : Family a L) : keeps M ⊥ := by
  intro e x hx
  rw [show x = 0 from hx,Matrix.mulVec_zero]
  exact Submodule.zero_mem _

theorem keeps_top (M : Family a L) : keeps M ⊤ := fun _ _ _ => Submodule.mem_top

@[simp] theorem ranks_bottom : ranks (⊥ : Subspaces a L) = 0 := by
  funext v
  simp [Block.ranks]

theorem ranks_mod (A B : Subspaces a L) : ranks (A ⊔ B) + ranks (A ⊓ B) = ranks A + ranks B := by
  funext v
  simpa only [Block.ranks,Pi.sup_apply,Pi.inf_apply,Pi.add_apply,Nat.cast_add] using
    congrArg (fun t : ℕ => (t : ℤ)) (Submodule.finrank_sup_add_finrank_inf_eq (A v) (B v))

theorem Cut.bot (w : Weight ι n) (M : Family a L) : Cut w M ⊥ :=
  ⟨keeps_bot _,by simp⟩

theorem Semistable.top (h : Semistable w M) : Cut w M ⊤ := ⟨keeps_top _,h.zero⟩

theorem Semistable.lattice (h : Semistable w M) (u : Cut w M A) (v : Cut w M B) :
    Cut w M (A ⊔ B) ∧ Cut w M (A ⊓ B) := by
  have gs := keeps_sup u.keep v.keep
  have gi := keeps_inf u.keep v.keep
  have hs := h.nonneg _ gs
  have hi := h.nonneg _ gi
  have he := congrArg w (ranks_mod A B)
  rw [map_add,map_add,u.zero,v.zero] at he
  exact ⟨⟨gs,by omega⟩,⟨gi,by omega⟩⟩

theorem Semistable.inf (h : Semistable w M) (u : Cut w M A) (v : Cut w M B) :
    Cut w M (A ⊓ B) := (h.lattice u v).2

theorem Semistable.sup (h : Semistable w M) (u : Cut w M A) (v : Cut w M B) :
    Cut w M (A ⊔ B) := (h.lattice u v).1

theorem Quiet.self (A : Subspaces a L) : Quiet w D M A A :=
  fun _ _ l r s => False.elim (s.lt.not_ge (r.trans l))

theorem Quiet.sub (h : Quiet w D M A B) (l : A ≤ C) (r : E ≤ B) :
    Quiet w D M C E :=
  fun _ _ lo hi => h _ _ (l.trans lo) (hi.trans r)

variable [Fintype ι]

def length (A : Subspaces a L) := ∑ v, finrank L (A v)

theorem length_strict {A B : Subspaces a L} (le : A ≤ B) (ne : A ≠ B) :
    length A < length B := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
  exact Finset.sum_lt_sum (fun i _ => Submodule.finrank_mono (le i))
    ⟨v,Finset.mem_univ v,Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le v) hv)⟩

theorem largest (p : Subspaces a L → Prop) (init : p ⊥)
    (closed : ∀ U V, p U → p V → p (U ⊔ V)) :
    ∃ U, p U ∧ ∀ V, p V → V ≤ U := by
  classical
  let t := length (⊤ : Subspaces a L)
  let q (k : ℕ) := ∃ A, p A ∧ t - length A = k
  have he : ∃ k, q k := ⟨_,⊥,init,rfl⟩
  obtain ⟨U,hU,hu⟩ := Nat.find_spec he
  refine ⟨U,hU,?_⟩
  intro V hV
  have hm := Nat.find_min' he (show q (t-length (U ⊔ V)) from
    ⟨_,closed U V hU hV,rfl⟩)
  have ht : length (U ⊔ V) ≤ t :=
    Finset.sum_le_sum fun i _ => Submodule.finrank_mono
      (show (U ⊔ V) i ≤ (⊤ : Subspaces a L) i from le_top)
  have heq : U = U ⊔ V := by
    by_contra hn
    have := length_strict le_sup_left hn
    omega
  exact le_sup_right.trans_eq heq.symm

theorem smallest (p : Subspaces a L → Prop) (init : p ⊤)
    (closed : ∀ U V, p U → p V → p (U ⊓ V)) :
    ∃ U, p U ∧ ∀ V, p V → U ≤ V := by
  classical
  let q (k : ℕ) := ∃ A, p A ∧ length A = k
  have he : ∃ k, q k := ⟨_,⊤,init,rfl⟩
  obtain ⟨U,hU,hu⟩ := Nat.find_spec he
  refine ⟨U,hU,?_⟩
  intro V hV
  have hm := Nat.find_min' he (show q (length (U ⊓ V)) from
    ⟨_,closed U V hU hV,rfl⟩)
  have heq : U ⊓ V = U := by
    by_contra hn
    have := length_strict inf_le_left hn
    omega
  exact heq.symm.le.trans inf_le_right

end ThreePlane.Exchange.Obstruction
