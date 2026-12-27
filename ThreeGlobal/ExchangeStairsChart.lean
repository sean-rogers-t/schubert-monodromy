module

public import ThreeGlobal.ExchangeStairsBase

/-!
# Retaining the location in the two consecutive subset charts

An abstract chart supplies a subset action but does not specify its
first coordinate. Here each location is retained. A packet and any
incident face then have the same first coordinate.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile Letters Equiv Wreath Bundle

section

variable {G Ω I Λ Y : Type} [Group G] {π : G →* Perm Ω} {q : G →* Perm I}
    {i : I} {H : Subgroup G} {ρ : H →* Perm Λ} {α : Perm Λ →* Perm Y}

theorem Bundle.Chart.first_loc (c : Chart π q i ρ α)
    (s : Bundle.Section q i H) (x : Ω) : (c.product s x).1 = c.loc x := by
  obtain ⟨⟨k,y⟩,rfl⟩ := (c.product s).symm.surjective x
  rw [Equiv.apply_symm_apply,Chart.product_inv,c.proj,c.base,s.lift]

private def basedChart (f : Ω → I) (nat : ∀ g x, f (π g x) = q g (f x))
    {R : Ω → Prop} (base : ∀ x, f x = i ↔ R x)
    (e : Subtype R ≃ Y)
    (respects : ∀ (g : H) y,
      π g.val (e.symm y).val = (e.symm (α (ρ g) y)).val) :
    Chart π q i ρ α where
  loc := f
  proj := nat
  place y := (e.symm y).val
  inj := fun _ _ h => e.symm.injective (Subtype.ext h)
  base y := (base _).mpr (e.symm y).prop
  cover := by
    intro x h
    exact ⟨e ⟨x,(base x).mp h⟩,by rw [e.symm_apply_apply]⟩
  respects := respects

end

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
    [CharZero K] [IsAlgClosed L] {n : ℕ} {ar : ι → Arrows n L}
    {r b t d : VectorZ ι n} {P : Fiber ar r}

variable [Fintype (Pool b P)]

theorem Way.located_old (w : Way) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b) :
    ∃ c : Chart (action K ar r) (indexAction K ar r b) (index b P)
        (poolAction K b P) (subsetAction _ (w.size b P)),
      (∀ X, c.loc X = index b X) ∧
      ∀ x y, Adj x.val y.val → Edge b (c.place x) (c.place y) := by
  obtain ⟨e,he⟩ := w.coordinates (P := P) rect q m iso
  refine ⟨basedChart (index b) (fun _ _ => rfl) (fun X => eq_comm.trans index_eq) e ?_,
    fun _ => rfl,?_⟩
  · intro g y
    change (partAction K b P g (e.symm y)).val = _
    apply congrArg Subtype.val
    symm
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    rw [he,(w.view_tracks (K := K)).map,← he,e.apply_symm_apply]
    rfl
  intro x y adj
  change Near (e.symm x) (e.symm y)
  have view (z) : w.view (e.symm z) = z.val := by rw [← he,e.apply_symm_apply]
  rw [← view x,← view y] at adj
  obtain ⟨u,hu,v,hv,h⟩ := adj
  obtain ⟨U,a,c⟩ := w.lift rect q m iso (e.symm x) u hu v hv
  exact (w.separates rect q m iso (c.unique h)) ▸ a

theorem Way.located_new (w : Way) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b) :
    ∃ c : Chart (action K ar (w.dimension r b)) (indexAction K ar r b) (index b P)
        (poolAction K b P) (subsetAction _ (w.size b P-1)),
      ∀ X A, w.inc b X A → c.loc A = index b X := by
  obtain ⟨e,he⟩ := w.face_coordinates (P := P) rect q m iso
  obtain ⟨f,hf,nat⟩ := w.class_map q m iso
  refine ⟨basedChart f nat (fun A => hf A P) e ?_,fun X A inc =>
    (hf A X).mpr ⟨base b X,inc⟩⟩
  intro g y
  let B := e.symm (subsetAction _ _ (poolAction K b P g) y)
  have moves (U : Part b P) (h : w.inc b U.val (e.symm y).val) :
      w.inc b (partAction K b P g U).val B.val := by
    apply (he B _).mpr
    dsimp only [B]
    rw [e.apply_symm_apply]
    apply w.move_subset g
    simpa only [e.apply_symm_apply] using (he _ U).mp h
  obtain ⟨U,V,h,k⟩ := w.oriented_edge q m iso (e.symm y)
  have a := moves U (by rw [← k]; exact w.inc_cut h)
  have c := moves V (by rw [← k,w.cut_symm h]; exact w.inc_cut (Edge.symm h))
  obtain ⟨_,hb⟩ := w.linked q m a c (m.ne (Edge.transport h g.val))
  rw [← k,← w.cut_move g.val h]
  exact hb

end ThreePlane.Exchange
