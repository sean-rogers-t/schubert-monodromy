module

public import ThreeGlobal.ExchangeLRCreatePieri
public import ThreeGlobal.ExchangeLRCreateCancel
public import ThreeGlobal.ExchangeLRCreateChoices
public import ThreeGlobal.ExchangeLRProductTransition

/-!
# Signed first-row recursion in any height

Each child deletes the first row, then removes a vertical strip.
Neither division nor a search through all smaller partitions is needed.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

theorem creation (l : List (Part k m)) (y z : Part k m) :
    (∑ v ∈ choices y, sign y v *
      ((∑ u : Part k m, if Strip u (amount y v) z then product (v::l) u else 0 : ℕ) : ℤ)) =
    (product (y::l) z : ℤ) := by
  have eq : choices y = Finset.univ.filter (Choice y) := by
    ext v
    simp [mem_choices]
  rw [eq,Finset.sum_filter]
  exact creation_of (Slice.factor k m) cancellation l y z

/-- Materialize child tables once, before visiting any output coefficient. -/
@[noinline] def children (y : Part k m) (child : Part k m → Vector) :
    Multiset (Part k m × Vector) :=
  (choices y).val.map fun v => (v, child v)

def combine (I : Index k m) (b : ℕ) (y : Part k m) (c : Multiset (Part k m × Vector))
    (z : Part k m) : ℕ :=
  (c.map fun p => sign y p.1 *
    (liftRow (bucket I.layers (b + size p.1)) (atPart p.2) z : ℤ)).sum.toNat

theorem lift_eq (I : Index k m) (f : Part k m → ℕ) (z : Part k m) {b d : ℕ}
    (ar : b + d = size z) :
    liftRow (bucket I.layers b) f z = ∑ v : Part k m, if Strip v d z then f v else 0 := by
  rw [I.layers_eq,I.items_eq,liftRow_eq,advance_eq _ _ ar,states_eq]

theorem combine_eq (I : Index k m) (b : ℕ) (l : List (Part k m)) (y z : Part k m)
    (child : Part k m → Vector) (ar : b + size y = size z)
    (h : ∀ v ∈ choices y, ∀ u, atPart (child v) u = product (v::l) u) :
    combine I b y (children y child) z = product (y::l) z := by
  rw [combine,children,Multiset.map_map]
  refine Eq.trans (congrArg Int.toNat ?_) (Int.toNat_natCast _)
  refine Eq.trans ?_ (creation l y z)
  change (∑ v ∈ choices y, sign y v *
    (liftRow (bucket I.layers (b + size v)) (atPart (child v)) z : ℤ)) = _
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [funext (h v hv),lift_eq I _ z (d := amount y v)]
  have le := choice_le _ _ ((mem_choices ..).mp hv)
  unfold amount
  omega

end ThreePlane.Compute.LR.Product.Create
