module

public import ThreeGlobal.ExchangeWreathParity

/-!
# Opposite signs on complementary subsets

A moving involution within one family need not be classified on letters.
For a letter u carried to w on the other side of T, every subset containing
u and excluding w moves out of that slice. Adjacent points of the slice
must have equal signs. Both T and the image of its complement are there.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G I J Λ Z : Type} [Group G] {q : G →* Perm I} {j : ℕ}
  {d : I ≃ J × Subsets Λ j} {g : G} {side : I → Z}

/-- Connectivity while holding one letter inside and another outside. -/
theorem slice_constant {u w : Λ} (F : Subsets Λ j → Z)
    (eq : ∀ a b, u ∈ a.val → w ∉ a.val → u ∈ b.val → w ∉ b.val →
      Adj a.val b.val → F a = F b)
    {s t : Subsets Λ j} (us : u ∈ s.val) (ws : w ∉ s.val)
    (ut : u ∈ t.val) (wt : w ∉ t.val) : F s = F t := by
  classical
  induction s using WellFounded.induction (measure (fun a : Subsets Λ j => (a.val \ t.val).card)).wf with
  | h s ih =>
    by_cases same : s = t
    · rw [same]
    obtain ⟨a,ha,at'⟩ := not_subset.mp (show ¬s.val ⊆ t.val from fun h =>
      same (Subtype.ext (eq_of_subset_of_card_le h (t.prop.trans s.prop.symm).le)))
    obtain ⟨b,hb,bs⟩ := not_subset.mp (show ¬t.val ⊆ s.val from fun h =>
      same (Subtype.ext (eq_of_subset_of_card_le h (s.prop.trans t.prop.symm).le).symm))
    let r := subsetAction Λ j (swap a b) s
    have step : Replace s.val r.val a b := swap_move s ha bs
    have ur : u ∈ r.val := (step u).mpr (.inr ⟨fun h => at' (h ▸ ut),us⟩)
    have wr : w ∉ r.val := fun h => ((step w).mp h).elim
      (fun e => wt (e.symm ▸ hb)) (fun e => ws e.2)
    apply (eq s r us ws ur wr ⟨a,ha,b,bs,step⟩).trans
    refine ih r ?_ ur wr
    change (r.val \ t.val).card < (s.val \ t.val).card
    rw [step.eq,insert_sdiff_of_mem _ hb,erase_sdiff_comm]
    exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨ha,at'⟩)

/-- Orientation on the moved indices. Adjacent moved indices belonging
to different swaps have equal signs. -/
structure Oriented (q : G →* Perm I) (d : I ≃ J × Subsets Λ j) (g : G)
    (side : I → Z) : Prop where
  flip : ∀ i, q g i ≠ i → side (q g i) ≠ side i
  adjacent : ∀ a s t, Adj s.val t.val →
    q g (d.symm (a,s)) ≠ d.symm (a,s) → q g (d.symm (a,t)) ≠ d.symm (a,t) →
    q g (d.symm (a,s)) ≠ d.symm (a,t) → side (d.symm (a,s)) = side (d.symm (a,t))

theorem Oriented.opposite [Fintype Λ] [DecidableEq Λ] (h : Oriented q d g side)
    (inv : Function.Involutive (q g)) {p : Perm Λ} {a : J}
    (moves : At q (subsetAction Λ j) d g a a p) {s t : Subsets Λ j} (compl : s.valᶜ = t.val)
    (ne : q g (d.symm (a,s)) ≠ d.symm (a,s)) :
    side (d.symm (a,s)) ≠ side (d.symm (a,t)) := by
  let P := subsetAction Λ j p
  have move (r : Subsets Λ j) : q g (d.symm (a,r)) = d.symm (a,P r) := moves.apply r
  have inv' (r : Subsets Λ j) : P (P r) = r := by
    have rr := inv (d.symm (a,r))
    rw [move,move] at rr
    exact (Prod.mk.inj (d.symm.injective rr)).2
  have moved : s ≠ P s := fun eq => ne ((move _).trans (congrArg (fun z => d.symm (a,z)) eq.symm))
  obtain ⟨u,hu,up⟩ := not_subset.mp (show ¬s.val ⊆ (P s).val from fun le =>
    moved (Subtype.ext (eq_of_subset_of_card_le le ((P s).prop.trans s.prop.symm).le)))
  have mem (r : Subsets Λ j) : p u ∈ (P r).val ↔ u ∈ r.val :=
    tracks_subsetAction Λ j p r u
  have ws : p u ∉ s.val := fun h => up ((mem (P s)).mp (by rwa [inv']))
  have ut : u ∈ (P t).val := by
    change u ∈ (subsetPerm j p t).val
    rw [mem_subsetPerm,← compl,mem_compl]
    exact fun v => up ((mem_subsetPerm p s u).mpr v)
  have wt : p u ∉ (P t).val := fun h => mem_compl.mp (compl.symm ▸ ((mem t).mp h)) hu
  have different {r v : Subsets Λ j} (ur : u ∈ r.val) (wv : p u ∉ v.val) :
      q g (d.symm (a,r)) ≠ d.symm (a,v) := by
    rw [move]
    intro eq
    have rv := (Prod.mk.inj (d.symm.injective eq)).2
    exact wv (rv ▸ ((mem r).mpr ur))
  have same := slice_constant (fun r : Subsets Λ j => side (d.symm (a,r)))
    (fun r v ur wr uv wv edge =>
      h.adjacent a r v edge (different ur wr) (different uv wv) (different ur wv)) hu ws ut wt
  have mt : q g (d.symm (a,t)) ≠ d.symm (a,t) := by
    intro eq
    have tt : P t = t := (Prod.mk.inj (d.symm.injective ((move t).symm.trans eq))).2
    exact different ut wt (by rw [tt]; exact eq)
  exact fun eq => h.flip _ mt (by rw [move,← same,eq])

end ThreePlane.Exchange.Wreath
