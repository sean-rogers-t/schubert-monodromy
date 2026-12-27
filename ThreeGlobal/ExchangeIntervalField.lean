module

public import ThreeGlobal.ExchangeIntervalSubgroup
public import ThreeGlobal.ExchangeGenericSplitting

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv Module

variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {π : (E ≃ₐ[F] E) →* Perm Ω} {x : Ω} {R T : Setoid Ω}
    {M N : IntermediateField F E} {H : Subgroup (E ≃ₐ[F] E)}

/-- The field of the chosen geometric point. -/
def fieldOf (π : (E ≃ₐ[F] E) →* Perm Ω) (x : Ω) : IntermediateField F E :=
  IntermediateField.fixedField (point π x)

/-- A partition supplies an intermediate field, contravariantly. -/
def atBlock (h : Invariant π R) (x : Ω) : IntermediateField F E :=
  IntermediateField.fixedField (block h x)

omit [IsGalois F E] in
theorem atBlock_le (h : Invariant π R) (x : Ω) : atBlock h x ≤ fieldOf π x :=
  IntermediateField.fixedField_le (point_le h x)

theorem fixed (op : IsOpen (H : Set (E ≃ₐ[F] E))) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen op⟩

variable (tr : ∀ a b, ∃ g, π g a = b)
    (op : IsOpen (point π x : Set (E ≃ₐ[F] E)))

include op
theorem fixing : (fieldOf π x).fixingSubgroup = point π x :=
  fixed op

theorem atBlock_fixing (h : Invariant π R) :
    (atBlock h x).fixingSubgroup = block h x :=
  fixed (Subgroup.isOpen_mono (point_le h x) op)

theorem field_le (m : M ≤ fieldOf π x) : point π x ≤ M.fixingSubgroup := by
  rw [← fixing op]
  exact IntermediateField.fixingSubgroup_le m

include tr
theorem field_degree : finrank F (fieldOf π x) = Nat.card Ω := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index E,fixing op,point_index tr]

theorem block_degree (h : Invariant π R) :
    classSize R x * finrank F (atBlock h x) = Nat.card Ω := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index E,atBlock_fixing op h,
    class_mul tr h]

theorem order_iff (h : Invariant π R) (k : Invariant π T) :
    atBlock k x ≤ atBlock h x ↔ R ≤ T := by
  constructor
  · intro e
    have s := IntermediateField.fixingSubgroup_le e
    rw [atBlock_fixing op,atBlock_fixing op] at s
    exact (block_le tr h k x).mp s
  exact fun u => IntermediateField.fixedField_le ((block_le tr h k x).mpr u)

theorem atBlock_rel (m : M ≤ fieldOf π x) :
    atBlock (rel_inv tr (field_le op m)) x = M := by
  rw [atBlock,block_rel,InfiniteGalois.fixedField_fixingSubgroup]

/-- The entire field interval, with its order reversed, is the
lattice of invariant partitions. -/
def fieldIso (tr : ∀ a b, ∃ g, π g a = b)
    (op : IsOpen (point π x : Set (E ≃ₐ[F] E))) :
    {R : Setoid Ω // Invariant π R} ≃o
      OrderDual {M : IntermediateField F E // M ≤ fieldOf π x} where
  toFun R := OrderDual.toDual ⟨atBlock R.2 x,atBlock_le R.2 x⟩
  invFun M := ⟨_,rel_inv tr (field_le op (OrderDual.ofDual M).2)⟩
  left_inv := by
    rintro ⟨R,h⟩
    apply Subtype.ext
    change relation tr (field_le op (atBlock_le h x)) = R
    apply le_antisymm
    · rw [← block_le tr (rel_inv tr (field_le op (atBlock_le h x))) h x,
        block_rel,atBlock_fixing op]
    rw [← block_le tr h (rel_inv tr (field_le op (atBlock_le h x))) x,
      block_rel,atBlock_fixing op]
  right_inv := by
    rintro ⟨M,h⟩
    exact congrArg OrderDual.toDual (Subtype.ext (atBlock_rel tr op h))
  map_rel_iff' := by
    intro R T
    exact order_iff tr op R.2 T.2

end ThreePlane.Exchange.Wreath.Intervals
