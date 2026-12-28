module

public import ThreeGlobal.ExchangeDegreeGeometry
public import ThreeGlobal.ExchangeTightTables

/-! Optimal obstructions can always be witnessed in height four for
arity at least two. The same examples preserve more than ordinal ranks. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Profile ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place ThreePlane.Compute

variable {d L A B : ℕ}

/-- Test the general obstruction against arbitrary numbered actions.
Only one of the two geometric actions is needed for this upper bound. -/
theorem unique_of_no_factor {G H Ω Ψ : Type} [Group G] [Group H]
    {π : G →* Equiv.Perm Ω} {ρ : H →* Equiv.Perm Ψ} {xs ys : List (ℕ × ℕ)}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ}
    (left : Numbering π xs z) (right : Numbering ρ ys w)
    (hd : 1 ≤ d) (one : Nat.card Ω = d) (two : Nat.card Ψ = d)
    (no : ¬Factor d L) (same : SameSupport L z w) :
    xs = ys ∧ ∃ e, SameAction π ρ e := by
  suffices h : xs = ys from ⟨h,left.tower.same_of_eq right.tower h⟩
  by_contra ne
  exact no ((ambiguity_iff hd).mp ⟨xs,ys,left.tower.parameters,right.tower.parameters,
    left.tower.degree.symm.trans one,right.tower.degree.symm.trans two,
    ne,(view_iff left right).mp same⟩)

def swapList (A B : ℕ) := [(A,1),(B,1)]

theorem swap_view (lo : 2 ≤ A) (lt : A < B) :
    view L (swapList A B) = view L (swapList B A) ↔ L ≤ A := by
  by_cases small : L ≤ 1
  · simp [view,small,show L ≤ A by omega]
  by_cases two : L = 2
  · simp [view,two,offDiagonal,swapList,lo]
  simp [view,small,two,truncate,swapList]
  omega

section Swaps

/-- The same rectangle, degree and number of active flags.
All subtuple meets are observed at row-indexed steps, on one tuple. -/
structure SwapData (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (A B : ℕ) : Prop where
  first : classify 4 (2*((A-1)+(B-1))) (eight (A-1) (B-1)) = .positive (A*B) (swapList A B)
  second : classify 4 (2*((A-1)+(B-1))) (eight (B-1) (A-1)) = .positive (A*B) (swapList B A)
  solutions : ¬ ∃ e, SameAction (geometricAction K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (A-1) (B-1)))) (geometricAction K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (B-1) (A-1)))) e
  incidence : ¬ ∃ e, SameAction (incidenceAction K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (A-1) (B-1)))) (incidenceAction K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (B-1) (A-1)))) e
  tables : ∀ r, SameMeets K (2*((A-1)+(B-1))) (A-1) (B-1) (B-1) (A-1) r ↔ r ≤ A
  lifts : ∀ r, SameNumeric r
    (fun x y : GeoPoints (schubertMap K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (A-1) (B-1))))
      (AlgebraicClosure (CellField K (Fin (eight (A-1) (B-1)).length) (4+(2*((A-1)+(B-1)))))) => rankDistance incidentPlane 4 x y)
    (fun x y : GeoPoints (schubertMap K (4+(2*((A-1)+(B-1)))) (2*((A-1)+(B-1))) (rows 4 (eight (B-1) (A-1))))
      (AlgebraicClosure (CellField K (Fin (eight (B-1) (A-1)).length) (4+(2*((A-1)+(B-1)))))) => rankDistance incidentPlane 4 x y) ↔ r ≤ A

theorem swap_data (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (lo : 2 ≤ A) (lt : A < B) : SwapData K A B := by
  have u : 1 ≤ A-1 := by omega
  have v : 1 ≤ B-1 := by omega
  have eq : (2*((A-1)+(B-1))) = 2*((B-1)+(A-1)) := by omega
  have ha := eight_answer u v
  have hb := eight_answer v u
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A),Nat.sub_add_cancel (by omega : 1 ≤ B)] at ha
  rw [← eq,Nat.sub_add_cancel (by omega : 1 ≤ A),Nat.sub_add_cancel (by omega : 1 ≤ B),
    Nat.mul_comm B A] at hb
  obtain ⟨va,_,_,ga,ia⟩ := (classify_positive K ..).mp ha
  obtain ⟨vb,_,_,gb,ib⟩ := (classify_positive K ..).mp hb
  have sa := ((validInput_iff ..).mp va).2
  have sb := ((validInput_iff ..).mp vb).2
  obtain ⟨P⟩ := ga.full.nonempty
  obtain ⟨Q⟩ := gb.full.nonempty
  obtain ⟨⟨_,g⟩,⟨_,a⟩⟩ := ordered_flag_numbers sa P ((decode_flags sa P _).mpr ga)
  obtain ⟨⟨_,h⟩,⟨_,b⟩⟩ := ordered_flag_numbers sb Q ((decode_flags sb Q _).mpr gb)
  have ne : swapList A B ≠ swapList B A := by simp [swapList,lt.ne]
  refine ⟨ha,hb,fun ⟨_,s⟩ => ne (ga.unique_of_same gb s),
    fun ⟨_,s⟩ => ne (ia.unique_of_same ib s),?_,?_⟩
  · intro r
    rw [meets_iff u v rfl v u eq]
    exact (numeric_iff (tight_flags sa g rfl) (tight_flags sb h rfl)).trans
      ((view_iff g.1 h.1).trans (swap_view lo lt))
  intro r
  exact (numeric_iff (tight_incidence sa a rfl) (tight_incidence sb b rfl)).trans
    ((view_iff a.1 b.1).trans (swap_view lo lt))

end Swaps

end ThreePlane.Exchange.Wreath.Local
