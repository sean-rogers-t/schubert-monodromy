module

public import ThreeGlobal.RankObstructionMap

/-!
# The smallest subobject supporting the marked stable dimensions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

structure Support (M : Family a L) where
  w : Weight ι n
  mark : Set (VectorZ ι n)
  semi : Semistable w M
  active : ¬Quiet w mark M ⊥ ⊤

namespace Support

def Upper (p : Support M) (I : Subspaces a L) : Prop :=
  Cut p.w M I ∧ Quiet p.w p.mark M I ⊤

def Lower (p : Support M) (I : Subspaces a L) : Prop :=
  Cut p.w M I ∧ Quiet p.w p.mark M ⊥ I

structure Least (p : Support M) (I : Subspaces a L) : Prop where
  upper : p.Upper I
  least : ∀ U, p.Upper U → I ≤ U

variable {p : Support M} {q : Support M}

theorem least_exists [Fintype ι] (p : Support M) : ∃ I, p.Least I := by
  obtain ⟨I,hi,le⟩ := smallest p.Upper ⟨p.semi.top,Quiet.self _⟩ (by
    rintro U V ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨p.semi.inf u v,hu.inter hv p.semi u v⟩)
  exact ⟨I,hi,le⟩

theorem Lower.bot (p : Support M) : p.Lower ⊥ := ⟨Cut.bot _ _,Quiet.self _⟩

theorem Lower.sup (u : p.Lower A) (v : p.Lower B) : p.Lower (A ⊔ B) :=
  ⟨p.semi.sup u.1 v.1,u.2.union v.2 p.semi u.1 v.1⟩

theorem Least.active (h : p.Least A) : ¬p.Lower A := by
  intro e
  exact p.active (e.2.extend h.upper.2 p.semi e.1 bot_le le_top)

theorem Least.onto (h : p.Least A) (u : Cut p.w M B) (l : B ≤ A)
    (e : Quiet p.w p.mark M B A) : B = A :=
  le_antisymm l (h.least _ ⟨u,e.extend h.upper.2 p.semi h.upper.1 l le_top⟩)

/-- The S/I step uses the largest interval with neither kind of marked factor. -/
structure Largest (p q : Support M) (I : Subspaces a L) : Prop where
  left : p.Lower I
  right : q.Lower I
  greatest : ∀ U, p.Lower U → q.Lower U → U ≤ I

theorem largest_exists [Fintype ι] (p q : Support M) : ∃ I, Largest p q I := by
  obtain ⟨I,⟨hi,hj⟩,le⟩ := largest (fun U => p.Lower U ∧ q.Lower U)
    ⟨Lower.bot p,Lower.bot q⟩ (fun _ _ u v => ⟨u.1.sup v.1,u.2.sup v.2⟩)
  exact ⟨I,hi,hj,fun U l r => le U ⟨l,r⟩⟩

theorem Largest.symm (m : Largest p q I) : Largest q p I :=
  ⟨m.right,m.left,fun U u v => m.greatest U v u⟩

theorem Largest.minimal (m : Largest p q I) (u : Cut p.w M A) (v : Cut q.w M A)
    (l : I ≤ A) (h : Quiet p.w p.mark M I A) (k : Quiet q.w q.mark M I A) : A = I :=
  le_antisymm (m.greatest A ⟨u,m.left.2.extend h p.semi m.left.1 bot_le l⟩
    ⟨v,m.right.2.extend k q.semi m.right.1 bot_le l⟩) l

variable {X : VertexMaps a b L}

theorem Least.vanish (h : p.Least A) (t : Semistable p.w N)
    (hc : Cut p.w N C) (quiet : Quiet p.w p.mark N C E)
    (f : MapMod M N A C X) (sub : ∀ v x, x ∈ A v → X v *ᵥ x ∈ E v)
    (le : C ≤ E) : ∀ v x, x ∈ A v → X v *ᵥ x ∈ C v := by
  have q' := quiet.sub le_rfl (MapMod.push_le le sub)
  have u := h.upper.1
  have e := h.onto (f.weight p.semi t u hc).1 MapMod.pull_le
    ((f.intervals p.semi t u hc).backward q')
  intro v x hx
  exact (show x ∈ MapMod.pull X A C v from e.ge v hx).2

theorem Least.rigid (h : p.Least A)
    {Y : VertexMaps a a L} (f : MapMod M M A A Y) :
    ∀ v x, x ∈ A v → Y v *ᵥ x ∈ A v :=
  h.vanish p.semi h.upper.1 h.upper.2 f (fun _ _ _ => Submodule.mem_top) le_top

theorem Largest.vanish (m : Largest p q I) {X : VertexMaps a a L}
    (f : MapMod M M I I X) : ∀ v x, x ∈ I v → X v *ᵥ x ∈ I v := by
  have u := m.left.1
  have v := m.right.1
  have e := m.minimal (f.weight p.semi p.semi u u).2 (f.weight q.semi q.semi v v).2
    MapMod.le_push ((f.intervals p.semi p.semi u u).forward MapMod.pull_le
      (m.left.2.sub bot_le le_rfl)) ((f.intervals q.semi q.semi v v).forward MapMod.pull_le
      (m.right.2.sub bot_le le_rfl))
  exact fun v _ hx => e.le v (MapMod.mem_push _ hx)

end Support

end ThreePlane.Exchange.Obstruction
