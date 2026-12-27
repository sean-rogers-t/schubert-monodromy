module

public import ThreeGlobal.ExchangeReduction
public import ThreeGlobal.ExchangeLabelAction

/-!
# Coordinates of the nearest neighbors

The first coordinate records the quotient by the common intersection,
and the second records the addition modulo the given solution. They
take values in a single set of labels. Rectangularity requires that any
two realized cuts on opposite sides occur together at a neighbor.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r b : VectorZ ι n} {X Y Z W : Fiber ar r}
    {u v : Label ar}

/-- Combine the lower cut of Y with the upper cut of Z at X. -/
def Rectangular (ar : ι → Arrows n L) (r b : VectorZ ι n) : Prop :=
  ∀ X Y Z : Fiber ar r, Edge b X Y → Edge b X Z →
    ∃ W : Fiber ar r, Edge b X W ∧ X.val ⊓ W.val = X.val ⊓ Y.val ∧
      X.val ⊔ W.val = X.val ⊔ Z.val

def outLetter (X Y : Fiber ar r) : Label ar := label ar (X.val ⊓ Y.val) X.val

def Out (b : VectorZ ι n) (X : Fiber ar r) : Set (Label ar) :=
  {u | ∃ Y, Edge b X Y ∧ outLetter X Y = u}

def In (b : VectorZ ι n) (X : Fiber ar r) : Set (Label ar) :=
  {u | ∃ Y, Edge b X Y ∧ outLetter Y X = u}

theorem Edge.mem_out (e : Edge b X Y) : outLetter X Y ∈ Out b X := ⟨Y,e,rfl⟩
theorem Edge.mem_in (e : Edge b X Y) : outLetter Y X ∈ In b X := ⟨Y,e,rfl⟩

/-- The outgoing letter of the reverse edge is the upper label at X. -/
theorem outLetter_reverse (X Y : Fiber ar r) :
    outLetter Y X = label ar X.val (X.val ⊔ Y.val) := by
  rw [outLetter,label_transpose Y.property.1 X.property.1,sup_comm]

theorem outLetter_move (g : fixing K ar) (X Y : Fiber ar r) :
    outLetter (action K ar r g X) (action K ar r g Y) = labelAction K ar g (outLetter X Y) := by
  rw [outLetter,outLetter,action_val,action_val,← map_inf,label_move]

theorem out_move_iff (g : fixing K ar) (u : Label ar) :
    labelAction K ar g u ∈ Out b (action K ar r g X) ↔ u ∈ Out b X := by
  constructor
  · rintro ⟨Y,e,h⟩
    obtain ⟨Z,rfl⟩ := (action K ar r g).surjective Y
    have he := e.transport g⁻¹
    rw [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    rw [outLetter_move] at h
    exact ⟨Z,he,(labelAction K ar g).injective h⟩
  rintro ⟨Y,e,rfl⟩
  exact ⟨_,e.transport g,outLetter_move _ _ _⟩

theorem in_move_iff (g : fixing K ar) (u : Label ar) :
    labelAction K ar g u ∈ In b (action K ar r g X) ↔ u ∈ In b X := by
  constructor
  · rintro ⟨Y,e,h⟩
    obtain ⟨Z,rfl⟩ := (action K ar r g).surjective Y
    have he := e.transport g⁻¹
    rw [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    rw [outLetter_move] at h
    exact ⟨Z,he,(labelAction K ar g).injective h⟩
  rintro ⟨Y,e,rfl⟩
  exact ⟨_,e.transport g,outLetter_move _ _ _⟩

theorem Edge.sup_rank (e : Edge b X Y) : rk (X.val ⊔ Y.val) = r + b := by
  rw [rk_sup,e.ranks.1,X.property.2,Y.property.2]
  abel

variable [Fintype ι] [CharZero K]

/-- The zero packet supplies a rigid auxiliary for the lower differential. -/
theorem Edge.lower_rigid (e : Edge b X Y) (q : Problem K ar r) (iso : Isotropic r b) :
    HomZero ar ⊥ (X.val ⊓ Y.val) (X.val ⊓ Y.val) X.val := by
  have h := X.property.1.inf Y.property.1
  have h0 : HomZero ar ⊥ ⊥ ⊥ ⊤ := fun _ hx _ _ => hx
  have hs := solve_lower q.free X.property.1 (bot_preserved ar) h
    (by rw [inf_bot_eq]; exact bot_le) inf_le_left ((X.balanced q.zero).rigid q.free) h0
  rw [inf_bot_eq] at hs
  apply homZero_of_solve (bot_preserved ar) h h X.property.1 bot_le inf_le_left hs
  rw [rk_bot,sub_zero,e.ranks.1,X.property.2,sub_sub_cancel,iso.lower]

/-- The full packet supplies a rigid auxiliary for the upper differential. -/
theorem Edge.upper_rigid (e : Edge b X Y) (q : Problem K ar r) (iso : Isotropic r b) :
    HomZero ar X.val (X.val ⊔ Y.val) (X.val ⊔ Y.val) ⊤ := by
  have h := X.property.1.sup Y.property.1
  have h1 : HomZero ar ⊥ ⊤ ⊤ ⊤ := fun _ _ hx _ => hx
  have hs := solve_upper q.free X.property.1 (top_preserved ar) h
    le_sup_left (by rw [sup_top_eq]; exact le_top) ((X.balanced q.zero).rigid q.free) h1
  rw [sup_top_eq] at hs
  apply homZero_of_solve X.property.1 h h (top_preserved ar) le_sup_left le_top hs
  rw [rk_top,e.ranks.2,e.sup_rank,X.property.2,add_sub_cancel_left,iso.upper]

/-- Outgoing letters detect precisely the lower cut. -/
theorem Edge.same_out_iff (e : Edge b X Y) (f : Edge b X Z)
    (q : Problem K ar r) (iso : Isotropic r b) :
    outLetter X Y = outLetter X Z ↔ X.val ⊓ Y.val = X.val ⊓ Z.val := by
  refine ⟨label_lower_injective inf_le_left (e.ranks.1.trans f.ranks.1.symm)
    (e.lower_rigid q iso),fun h => ?_⟩
  rw [outLetter,outLetter,h]

/-- Incoming letters detect precisely the upper cut. -/
theorem Edge.same_in_iff (e : Edge b X Y) (f : Edge b X Z)
    (q : Problem K ar r) (iso : Isotropic r b) :
    outLetter Y X = outLetter Z X ↔ X.val ⊔ Y.val = X.val ⊔ Z.val := by
  rw [outLetter_reverse X Y,outLetter_reverse X Z]
  refine ⟨label_upper_injective le_sup_left (e.sup_rank.trans f.sup_rank.symm)
    (e.upper_rigid q iso),fun h => ?_⟩
  rw [h]

theorem Problem.letters_determine (q : Problem K ar r) (iso : Isotropic r b)
    (e : Edge b X Y) (f : Edge b X Z)
    (ho : outLetter X Y = outLetter X Z) (hi : outLetter Y X = outLetter Z X) :
    Y = Z := by
  exact Subtype.ext (determined_by_cuts X.property.1 Y.property.1 Z.property.1
    ((Y.balanced q.zero).rigid q.free) ((e.same_out_iff f q iso).mp ho)
    ((e.same_in_iff f q iso).mp hi)).symm

theorem Edge.letters_ne (e : Edge b X Y) (q : Problem K ar r) (m : Minimum ar r b) :
    outLetter X Y ≠ outLetter Y X := by
  rw [outLetter_reverse X Y,outLetter]
  apply label_disjoint le_sup_left
    (homZero_of_cuts X.val ((Y.balanced q.zero).rigid q.free))
  intro h
  have yx : Y.val ≤ X.val := le_sup_right.trans_eq h.symm
  exact m.ne e (Subtype.ext (eq_of_rk_le yx (X.property.2.trans Y.property.2.symm).le).symm)

/-- The two sides at X are disjoint since rectangularity realizes any
pair of labels on the same edge. -/
theorem Rectangular.disjoint (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (X : Fiber ar r) : Disjoint (Out b X) (In b X) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨Y,e,rfl⟩ ⟨Z,f,h⟩
  obtain ⟨W,g,hw,hs⟩ := rect X Y Z e f
  apply g.letters_ne q m
  rw [outLetter_reverse X Z] at h
  rw [outLetter_reverse X W,hs,h,outLetter,outLetter,hw]

/-- Every pair of an outgoing and an incoming letter specifies
a unique neighbor of X. -/
theorem Rectangular.existsUnique_neighbor (rect : Rectangular ar r b) (q : Problem K ar r)
    (iso : Isotropic r b) (ho : u ∈ Out b X) (hi : v ∈ In b X) :
    ∃! Y, Edge b X Y ∧ outLetter X Y = u ∧ outLetter Y X = v := by
  obtain ⟨Y,e,rfl⟩ := ho
  obtain ⟨Z,f,rfl⟩ := hi
  obtain ⟨W,g,hw,hs⟩ := rect X Y Z e f
  have h1 := (g.same_out_iff e q iso).mpr hw
  have h2 := (g.same_in_iff f q iso).mpr hs
  exact ⟨W,⟨g,h1,h2⟩,fun _ h => q.letters_determine iso h.1 g
    (h.2.1.trans h1.symm) (h.2.2.trans h2.symm)⟩

/-- The nearest-neighbor set as a product of the two sets of letters. -/
theorem Rectangular.neighbors (rect : Rectangular ar r b) (q : Problem K ar r)
    (iso : Isotropic r b) (X : Fiber ar r) :
    ∃ d : {Y // Edge b X Y} ≃ (↥(Out b X) × ↥(In b X)),
      ∀ Y, (d Y).1.val = outLetter X Y.val ∧ (d Y).2.val = outLetter Y.val X := by
  let d : {Y // Edge b X Y} → ↥(Out b X) × ↥(In b X) :=
    fun Y => (⟨_,Y.property.mem_out⟩,⟨_,Y.property.mem_in⟩)
  have hd : Function.Bijective d := by
    constructor
    · intro Y Z h
      exact Subtype.ext (q.letters_determine iso Y.property Z.property
        (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
    rintro ⟨u,v⟩
    obtain ⟨Y,⟨e,h1,h2⟩,_⟩ := rect.existsUnique_neighbor q iso u.property v.property
    exact ⟨⟨Y,e⟩,Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
  exact ⟨Equiv.ofBijective d hd,fun _ => ⟨rfl,rfl⟩⟩

end ThreePlane.Exchange
