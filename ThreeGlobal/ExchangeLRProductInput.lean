module

public import ThreeGlobal.ExchangeLRProductTable
public import ThreeGlobal.ExchangeInput

/-!
# The product of a labeled family

The public input is a list of partitions in decreasing row lengths,
including repeated and empty partitions. Invalid inputs keep the
existing position-specific diagnostics. Intermediate coefficients and
the numerical result use only natural numbers.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

open ThreePlane.Frame ThreePlane.Duality

variable {k n m t : ℕ} {ι : Type} [Fintype ι] {p : ι → Fin k → ℕ}

/-- Read the labels in any given order. -/
def ofShape (s : Shape p n m) (e : Fin t ≃ ι) : List (Part k m) :=
  List.ofFn fun i => ofRows (p (e i)) (s.rows _) (s.bound _)

theorem ofShape_labels (s : Shape p n m) (e : Fin t ≃ ι) :
    ∃ f : Fin (ofShape s e).length ≃ ι, ∀ i, labels (ofShape s e) i = p (f i) := by
  let a : (ofShape s e).length = t := List.length_ofFn
  refine ⟨(finCongr a).trans e, fun i => ?_⟩
  rw [labels, List.get_eq_getElem]
  unfold ofShape
  rw [List.getElem_ofFn]
  rfl

theorem degree_of_shape (F : Factor k m) (K : Type) [Field K] [CharZero K]
    (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = degree (ofShape s e) := by
  obtain rfl := s.size
  obtain ⟨f,hf⟩ := ofShape_labels s e
  have ar : ((ofShape s e).map size).sum = k*m := by
    rw [← labels_sum]
    simp only [hf]
    exact (Equiv.sum_comp f (fun i => ∑ j, p i j)).trans s.area
  rw [degree_eq F, top, ite_eq_left ar]
  have s' := labels_shape ar
  let C := AlgebraicClosure ℚ
  obtain ⟨u,_⟩ := ThreePlane.Exchange.flag_constants K C s
  obtain ⟨v,_⟩ := ThreePlane.Exchange.flag_constants C ℚ s'
  obtain ⟨g,_⟩ := ThreePlane.Exchange.Algorithm.Extension.relabel C s' s f
    (fun i => (hf i).symm)
  exact Nat.card_congr (u.trans (g.symm.trans v))

def fromPartitions (k m : ℕ) (l : List (List ℕ)) : Except InputError ℕ :=
  match h : validate k m l with
  | some e => .error e
  | none => .ok (degree (ofShape ((validate_eq_none_iff k m l).mp h).2 (Equiv.refl _)))

theorem fromPartitions_valid (F : Factor k m) (K : Type) [Field K] [CharZero K]
    {l : List (List ℕ)} (h : ValidInput k m l) :
    fromPartitions k m l = .ok (genericDegree K (k+m) m (rows k l)) := by
  rw [fromPartitions]
  split
  next h' => rw [(validate_iff_validInput k m l).mpr h] at h'; contradiction
  next h' => rw [degree_of_shape F K ((validate_eq_none_iff k m l).mp h').2 (Equiv.refl _)]

theorem fromPartitions_error {l : List (List ℕ)} {e : InputError} :
    fromPartitions k m l = .error e ↔ validate k m l = some e := by
  rw [fromPartitions]
  split <;> simp_all

end ThreePlane.Compute.LR.Product
