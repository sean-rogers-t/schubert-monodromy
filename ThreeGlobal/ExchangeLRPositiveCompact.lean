module

public import ThreeGlobal.ExchangeLRSliceSides

/-!
# The smallest occupied echelon cell gives a compact slice

Among pivot sets occurring on the intersection choose a set of greatest
codimension. Its closed coordinate Schubert condition now forces this
exact pivot set. A finite cover by bounded charts proves compactness.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Positive

open Module ThreePlane.Exchange
open Diag PairSystem Tangent Slice

variable {ι : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}
    {p : Fin k → Fin n}

def slice (p : Fin k → Fin n) (F : ι → Mat n n) (a : ι → Fin k → ℕ) (m : ℕ) :
    Set (Mat n k) := {X | Upper p X ∧ cuts F a m (cols X)}

private def box (n k : ℕ) : Set (Mat n k) :=
  Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin k => Metric.closedBall (0 : ℂ) 1

private theorem compact_box (n k : ℕ) : IsCompact (box n k) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

private theorem in_box {X : Mat n k} (h : ∀ j i, ‖X j i‖ ≤ 1) : X ∈ box n k := by
  intro j _ i _
  simpa [Metric.mem_closedBall] using h j i

private theorem compact_slice (s : Inside a n m) (hp : StrictMono p)
    (max : ∀ q, StrictMono q → (slice q F a m).Nonempty → codim q ≤ codim p) :
    IsCompact (slice p F a m) := by
  let B := plus (perm (Equiv.refl _)) F
  let b := plus (label p) a
  let K := fun q : Fin k → Fin n =>
    box n k ∩ {X : Mat n k | Diag.Chart q X ∧ cuts B b m (cols X)}
  have compact (q) : IsCompact (K q) :=
    (compact_box n k).inter_right (cuts_closed B b m q)
  have exactCell (q) (X) (h : X ∈ K q) :
      minor p X ≠ 0 ∧ normAt p X ∈ slice p F a m := by
    obtain ⟨_,cx,cut⟩ := h
    obtain ⟨r,hr,nz,u⟩ := upper_exists cx.rank
    have sol : cols (normAt r X) ∈ planes B b m := by
      rw [normAt_cols nz]
      exact ⟨(cols_dim X).trans cx.rank,cut⟩
    obtain ⟨le,c⟩ := (left_iff s hp hr u).mp sol
    have eq := eq_of_codim hp le (le_antisymm (codim_le_of_le le) (max r hr ⟨_,u,c⟩))
    subst r
    exact ⟨nz,u,c⟩
  have eq : slice p F a m = ⋃ q : Fin k → Fin n, normAt p '' K q := by
    ext X
    constructor
    · rintro ⟨u,c⟩
      obtain ⟨q,nz,bd⟩ := bounded u.1.rank
      have sol := (left_iff s hp hp u).mpr ⟨le_rfl,c⟩
      have h : normAt q X ∈ K q :=
        ⟨in_box bd,normAt_chart nz,by rw [normAt_cols nz]; exact sol.2⟩
      refine Set.mem_iUnion.mpr ⟨q,_,h,?_⟩
      have z := (exactCell q _ h).1
      exact (normAt_chart z).unique u.1 ((normAt_cols z).trans (normAt_cols nz))
    intro h
    obtain ⟨q,Y,hY,rfl⟩ := Set.mem_iUnion.mp h
    exact (exactCell q Y hY).2
  rw [eq]
  exact isCompact_iUnion fun q => (compact q).image_of_continuousOn fun X h =>
    (continuousAt_normAt (exactCell q X h).1).continuousWithinAt

theorem exists_compact (s : Inside a n m) (sol : (planes F a m).Nonempty) :
    ∃ p : Fin k → Fin n, StrictMono p ∧ (slice p F a m).Nonempty ∧ IsCompact (slice p F a m) := by
  classical
  obtain ⟨H,hH,c⟩ := sol
  obtain ⟨X,hX⟩ := matrix_exists H hH
  obtain ⟨r,hr,nz,u⟩ := upper_exists ((cols_dim X).symm.trans (by rw [hX,hH]))
  let S := Finset.univ.filter fun q => StrictMono q ∧ (slice q F a m).Nonempty
  have mem (q) : q ∈ S ↔ StrictMono q ∧ (slice q F a m).Nonempty := by simp [S]
  have h : r ∈ S := (mem r).mpr ⟨hr,_,u,by rw [normAt_cols nz,hX]; exact c⟩
  obtain ⟨p,v,max⟩ := Finset.exists_max_image S codim ⟨r,h⟩
  obtain ⟨hp,non⟩ := (mem p).mp v
  exact ⟨p,hp,non,compact_slice s hp fun q hq h' => max _ ((mem q).mpr ⟨hq,h'⟩)⟩

end ThreePlane.Compute.LR.Positive
