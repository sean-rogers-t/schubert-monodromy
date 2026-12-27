module

public import ThreeGlobal.ExchangeStairsChart

/-!
# Consecutive exact layers with the same component coordinates

At size j−1 the child action is primitive even for 2j = N. Thus the
full action theorem reorders on the face problem. The common letter
transport then gives a full layer at size j in the original charts.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Letters Equiv Wreath Bundle

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [CharZero K] [IsAlgClosed L] {n : ℕ} {ar : ι → Arrows n L}
    {r b t d : VectorZ ι n} {P : Fiber ar r}

variable [IsAlgClosed K] [Fintype (Pool b P)] [Fintype (Index ar r b)] [Nonempty (Index ar r b)]

theorem Way.layers (w : Way) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (onto : Function.Surjective (poolAction K b P))
    (lo : 2 ≤ w.size b P) (hi : 2 * w.size b P ≤ Fintype.card (Pool b P)) :
    ∃ (e : Fiber ar r ≃ Index ar r b × Subsets (Pool b P) (w.size b P))
      (v : w.Faces ar r b ≃ Index ar r b × Subsets (Pool b P) (w.size b P-1)),
      Full (indexAction K ar r b) ∧
      Exact (action K ar r) (indexAction K ar r b) (subsetAction _ (w.size b P)) e ⊥ ∧
      Exact (action K ar (w.dimension r b)) (indexAction K ar r b)
        (subsetAction _ (w.size b P-1)) v ⊥ ∧
      (∀ i x y, Adj x.val y.val → Edge b (e.symm (i,x)) (e.symm (i,y))) ∧
      (∀ X, (e X).1 = index b X) ∧
      (∀ g A, (v (action K ar (w.dimension r b) g A)).1 =
        indexAction K ar r b g (v A).1) ∧
      ∀ X A, w.inc b X A → (v A).1 = index b X := by
  obtain ⟨s⟩ := q.section_exists (b := b) P
  obtain ⟨c,loc,near⟩ := w.located_old (P := P) rect q m iso
  obtain ⟨a,hv⟩ := w.located_new (P := P) rect q m iso
  have con : Consecutive (action K ar r) (action K ar (w.dimension r b))
      (indexAction K ar r b) (c.product s) (a.product s) :=
    ⟨fun g => ⟨_, c.transports s g, a.transports s g⟩, a.local_surj s onto⟩
  have full := (w.problem q iso).full (w.positive q m iso)
  obtain ⟨prev,stage⟩ := full_reorder (by omega) (by omega) (by omega)
    (fun g => ⟨_,a.transports s g⟩) con.inside full
  refine ⟨c.product s,a.product s,prev,con.upgrade lo hi stage,stage,?_,
    fun X => (c.first_loc s X).trans (loc X),?_,
    fun X A inc => (a.first_loc s A).trans (hv X A inc)⟩
  · intro i x y adj
    rw [Chart.product_inv,Chart.product_inv]
    exact Edge.transport (near x y adj) (s.send i)
  intro g A
  rw [a.first_loc,a.proj,a.first_loc]

end ThreePlane.Exchange
