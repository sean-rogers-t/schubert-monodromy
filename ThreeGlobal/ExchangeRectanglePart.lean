module

public import ThreeGlobal.ExchangePool

/-!
# The single-exchange graph inside a component
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


variable [Fintype (Pool b P)] {U V W : Part b P} {u v : Pool b P}
  [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Rectangular.read (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) (hu : u ∈ lowerSide U)
    (hv : v ∉ lowerSide U) (rep : Replace (lowerSide U) (lowerSide V) u v) :
    outLetter U.val V.val = u.val ∧ outLetter V.val U.val = v.val := by
  have inside := (mem_lowerSide _ _).mp hu
  have outside := (rect.upper_iff q m U v).mp hv
  have rem : u ∉ lowerSide V := by
    rw [rep u]
    rintro (eq|⟨ne,_⟩)
    · exact hv (eq ▸ hu)
    · exact ne rfl
  have add := (mem_lowerSide v V).mp ((rep v).mpr (.inl rfl))
  rw [mem_lowerSide] at rem
  rw [rect.exchange_out q m e] at rem add
  constructor
  · by_contra ne
    exact rem (Or.inr ⟨inside,Ne.symm ne⟩)
  rcases add with eq|⟨h,_⟩
  · exact Eq.symm eq
  exact (Set.disjoint_left.mp (rect.disjoint q m _) h outside).elim

theorem Rectangular.shared (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Shared (Near (P := P) (b := b)) lowerSide := by
  intro A B C e f u v w x hu hv hw hx a c same
  by_cases h : B = C
  · exact Or.inl h
  have ne : B.val ≠ C.val := fun r => h (Subtype.ext r)
  obtain ⟨lo,up⟩ := rect.read q m e hu hv a
  obtain ⟨lo',up'⟩ := rect.read q m f hw hx c
  right
  rcases same with rfl|rfl
  · exact (Edge.common_lower e q m
      ((Edge.same_out_iff e f q iso).mp (lo.trans lo'.symm)) ne).1
  exact (Edge.common_upper e q m
    ((Edge.same_in_iff e f q iso).mp (up.trans up'.symm)) ne).1

theorem Rectangular.rectangle (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Rectangle (Near (P := P) (b := b)) lowerSide (lowerSide (base b P)).card :=
  ⟨fun e => Edge.symm e, fun U => rect.card q m U _, fun _ _ => rect.adj q m,
    rect.lift q m iso, rect.shared q m iso⟩

theorem Rectangular.separates (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Function.Injective (lowerSide (P := P) (b := b)) := by
  classical
  exact (rect.rectangle q m iso).injective path_internal

theorem Orbital.part_trans (o : Orbital K ar r b) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (h : u ∈ lowerSide U ↔ v ∈ lowerSide U) :
    ∃ g, partAction K b P g U = U ∧ poolAction K b P g u = v := by
  by_cases hu : u ∈ lowerSide U
  · obtain ⟨A,e,a⟩ := (mem_lowerSide _ _).mp hu
    obtain ⟨B,f,c⟩ := (mem_lowerSide _ _).mp (h.mp hu)
    obtain ⟨g,hg,x⟩ := o _ _ _ _ e f
    let l : stabilizer K b P := ⟨g,member_of_fix U hg⟩
    refine ⟨l,Subtype.ext hg,Subtype.ext ?_⟩
    rw [pool_val, ← a, ← c, ← outLetter_move]
    change outLetter (action K ar r g U.val) (action K ar r g A) = _
    rw [hg,x]
  · obtain ⟨A,e,a⟩ := (rect.upper_iff q m _ _).mp hu
    obtain ⟨B,f,c⟩ := (rect.upper_iff q m _ _).mp (mt h.mpr hu)
    obtain ⟨g,hg,x⟩ := o _ _ _ _ e f
    let l : stabilizer K b P := ⟨g,member_of_fix U hg⟩
    refine ⟨l,Subtype.ext hg,Subtype.ext ?_⟩
    rw [pool_val, ← a, ← c, ← outLetter_move]
    change outLetter (action K ar r g A) (action K ar r g U.val) = _
    rw [hg,x]

end ThreePlane.Exchange
