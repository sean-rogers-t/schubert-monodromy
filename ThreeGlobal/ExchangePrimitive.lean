module

public import ThreeGlobal.ExchangeStar
public import ThreeGlobal.ExchangePermConverse

/-!
# Classification of the primitive action outside double transitivity

Identify the finite alphabet, realize every exchange and apply the
supported-permutation argument. All the geometric hypotheses come from
the free-arrow action of the original independent flags.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Letters Equiv ThreePlane.Place ThreePlane.Bridge ThreePlane.Frame ThreePlane.Cover

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}


variable [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {b : VectorZ ι n}

theorem Problem.model_isotropic (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) (o : Orbital K ar r b) (p : Primitive (action K ar r))
    (nt : ¬ Twice (action K ar r)) : SubsetModel (action K ar r) := by
  classical
  let := q.finite
  let : Finite (Alphabet ar r b) := alphabet_finite
  let := Fintype.ofFinite (Alphabet ar r b)
  obtain ⟨X,Y,e⟩ := m.attains
  let : Nonempty (Fiber ar r) := ⟨X⟩
  have full := (o.rectangular q iso).fullStar q m p
  have missing := mt o.twice nt
  push Not at missing
  obtain ⟨size,strict,model⟩ := (o.labels q m iso full X).classify_noncomplete p m.attains missing
  exact model_of_full (by omega) strict model

theorem Problem.model (q : Problem K ar r) (m : Minimum ar r b) (o : Orbital K ar r b)
    (p : Primitive (action K ar r)) (nt : ¬ Twice (action K ar r)) :
    SubsetModel (action K ar r) := by
  obtain ⟨t,d,f,u,i⟩ := m.noncomplete_reduction q p nt o
  have s := u.same i
  exact s.model (u.target.model_isotropic i.nearest i.iso (u.orbital i o)
    (s.primitive p) (mt s.symm.twice nt))

omit [IsAlgClosed L] in
theorem model_of_not_twice {k m : ℕ} {parts : ι → Fin k → ℕ} (s : Shape parts n m)
    (p : Primitive (geometricAction K n m parts))
    (nt : ¬ Twice (geometricAction K n m parts)) :
    SubsetModel (geometricAction K n m parts) := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi, euler_shape s⟩
  have nt' := mt u.same.symm.twice nt
  have hn : Nontrivial (Fiber ar (ranks (heights s) k)) := by
    by_contra h
    let := not_nontrivial_iff_subsingleton.mp h
    exact nt' (fun X Y _ _ ne _ => (ne (Subsingleton.elim X Y)).elim)
  obtain ⟨b,hb⟩ := q.minimum
  exact u.same.model (q.model hb (u.orbital b) (u.same.primitive p) nt')

end ThreePlane.Exchange
