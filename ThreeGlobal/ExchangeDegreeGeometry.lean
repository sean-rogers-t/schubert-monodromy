module

public import ThreeGlobal.ExchangeDegreeView
public import ThreeGlobal.ExchangeTightRealize

/-!
# The exact degree obstruction for the two geometric actions

Each ambiguous pair of lists gives a single pair of ordinary Schubert
problems witnessing ambiguity on both actions, uniformly over all
algebraically closed fields of characteristic zero.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Duality ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Pair ThreePlane.Place

variable {d L : ℕ}

def AtDegree (d L : ℕ) : Prop :=
  ∃ (u v k m j w : ℕ) (a : Fin u → Fin k → ℕ) (b : Fin v → Fin j → ℕ)
    (xs ys : List (ℕ × ℕ)),
    Shape a (k+m) m ∧ Shape b (j+w) w ∧
    (∀ i, ∃ t, 0 < a i t) ∧ (∀ i, ∃ t, 0 < b i t) ∧
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      genericDegree K (k+m) m a = d ∧ genericDegree K (j+w) w b = d ∧
      Indistinguishable L (geometricAction K (k+m) m a) xs (rankDistance flagPlane k)
        (geometricAction K (j+w) w b) ys (rankDistance flagPlane j) ∧
      Indistinguishable L (incidenceAction K (k+m) m a) xs (rankDistance incidentPlane k)
        (incidenceAction K (j+w) w b) ys (rankDistance incidentPlane j)

theorem AtDegree.ambiguous (h : AtDegree d L) : Ambiguity d L := by
  obtain ⟨_,_,_,_,_,_,_,_,xs,ys,_,_,_,_,all⟩ := h
  obtain ⟨dx,dy,⟨bad,_,_,a,b,same⟩,_⟩ := all (AlgebraicClosure ℚ)
  exact ⟨xs,ys,a.1.tower.parameters,b.1.tower.parameters,
    a.1.tower.degree.symm.trans dx,b.1.tower.degree.symm.trans dy,
    fun eq => bad (a.1.tower.same_of_eq b.1.tower eq),(view_iff a.1 b.1).mp same⟩

theorem Ambiguity.atDegree (h : Ambiguity d L) : AtDegree d L := by
  obtain ⟨xs,ys,x,y,ex,ey,ne,eq⟩ := h
  obtain ⟨a,sa,activeA,allA⟩ := realize_tight_fin x (le_refl _)
  obtain ⟨b,sb,activeB,allB⟩ := realize_tight_fin y (le_refl _)
  refine ⟨_,_,_,_,_,_,a,b,xs,ys,sa,sb,activeA,activeB,fun K _ _ _ => ?_⟩
  have left := (allA K).1
  have right := (allB K).1
  obtain ⟨P⟩ := left.full.nonempty
  obtain ⟨Q⟩ := right.full.nonempty
  obtain ⟨g,i⟩ := ordered_flag_numbers sa P ((decode_flags sa P _).mpr left)
  obtain ⟨f,j⟩ := ordered_flag_numbers sb Q ((decode_flags sb Q _).mpr right)
  exact ⟨left.degree.trans ex,right.degree.trans ey,
    (alternative_iff_view g f).mpr ⟨ne,eq⟩,(alternative_iff_view i j).mpr ⟨ne,eq⟩⟩

theorem atDegree_iff (hd : 1 ≤ d) : AtDegree d L ↔ Factor d L :=
  Iff.trans ⟨AtDegree.ambiguous,Ambiguity.atDegree⟩ (ambiguity_iff hd)

/-- In the meaningful range the obstruction has a strict smaller side. -/
theorem atDegree_iff_factors (hd : 1 ≤ d) (large : 2 ≤ L) :
    AtDegree d L ↔ ∃ A B : ℕ, L ≤ A ∧ A < B ∧ d = A*B := by
  rw [atDegree_iff hd,Factor]
  split
  · omega
  exact Iff.rfl

theorem atDegree_lower (hd : 1 ≤ d) (large : 2 ≤ L) (h : AtDegree d L) :
    L*(L+1) ≤ d := by
  obtain ⟨A,B,lo,lt,rfl⟩ := (atDegree_iff_factors hd large).mp h
  exact Nat.mul_le_mul lo (by omega)

end ThreePlane.Exchange.Wreath.Local
