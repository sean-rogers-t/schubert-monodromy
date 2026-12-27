module

public import ThreeGlobal.MovingArc
public import ThreeGlobal.MovingFrame
public import ThreeGlobal.MovingLine
public import ThreeGlobal.MovingProjection
public import ThreeBridge.Count

/-!
# No third-order contact at a finite divisorial Schubert intersection

A putative second lift would give a line of flag tuples with a fixed
nontransverse solution and a moving solution. The line must remain on
the same prime divisor. The two solutions would have algebraic pivot
coordinates over the moving frame field, contrary to the nonzero slope.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Moving

open Module ThreePlane.Frame ThreePlane.Cover
open scoped Cardinal

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype ι] {k m n : ℕ} {a : ι → Fin k → ℕ} {g : ι → Frame L (Fin n)}
    {H : Submodule L (Fin n → L)} {X Z : End L (Fin n → L)}

/-- The auxiliary field can always be enlarged before applying the
criterion. There is no restriction on the number of critical solutions. -/
theorem no_second_lift_big (big : ℵ₀ ≤ Algebra.trdeg K L)
    (s : Shape a n m) (d : Divisorial K g) (fin : Finite ↥(solutions g a m))
    (h : Solution g a m H) (hx : CriticalAt H (steps g a m) X) :
    ¬ ∀ i j, SecondLift H (steps g a m i j) X Z := by
  intro hz
  obtain ⟨r,hr,fix,detect⟩ := exists_moving_projection H
  obtain ⟨Y,B,ne,hy,yr,arc⟩ := exists_arc s d h hx hz r hr fix
  obtain ⟨c,hc,delta⟩ := detect Y ne hy yr
  let J := ι × Fin n × Fin n
  let y (q : J) := B q.1 (g q.1 q.2.1) q.2.2
  let w := Sum.elim (flagEntries g) (Sum.elim y (fun _ : Unit => c))
  let E := IntermediateField.adjoin K (Set.range w)
  have hg : ∀ i, flagEntries g i ∈ E :=
    fun i => IntermediateField.subset_adjoin K _ ⟨Sum.inl i,rfl⟩
  have hb : ∀ i, y i ∈ E :=
    fun i => IntermediateField.subset_adjoin K _ ⟨Sum.inr (Sum.inl i),rfl⟩
  have hc' : c ∈ E := IntermediateField.subset_adjoin K _ ⟨Sum.inr (Sum.inr ()),rfl⟩
  obtain ⟨t,ht⟩ := exists_transcendental big w
  obtain ⟨g',he⟩ := exists_moving_frame g B E hg (fun i j l => hb (i,j,l)) ht
  obtain ⟨fixed,moved,bad⟩ := arc t g' he
  have relation (q : J) : flagEntries g' q = flagEntries g q + t * y q := by
    unfold flagEntries
    rw [he]
    rfl
  have dep : ¬ AlgebraicIndependent K (flagEntries g') :=
    fun hi => bad (independent_transverse hi a m H)
  obtain ⟨same,trans⟩ := line_obstruction E hg hb hc' hc ht relation
    (divisorial_iff_height_le_one.mp d) dep
  obtain ⟨σ,hσ⟩ := move_tuple_of_ker same
  have fin' := finite_solutions_change σ hσ fin
  obtain ⟨u,j,l,hd⟩ := delta t
  apply trans
  rw [← hd]
  exact (algebraic_of_finite_orbit' _ _ (finite_pivot_orbit K fin' moved u j l)).sub
    (algebraic_of_finite_orbit' _ _ (finite_pivot_orbit K fin' fixed u j l))

open LocalLength ThreePlane.Affine

/-- On any common graph chart all tangent spaces have dimension at
most one and nonzero tangents are obstructed at the next order. -/
theorem simple_chart_big (big : ℵ₀ ≤ Algebra.trdeg K L)
    (s : Shape a n m) (d : Divisorial K g) (fin : Finite ↥(solutions g a m))
    (h : Solution g a m H) (r : Retraction H) :
    ∀ (π : Solution.ringAt r g a m →ₐ[L] L) (f : Dual L (Solution.ringAt r g a m)),
      First π f → f ≠ 0 → Spans π f ∧ ¬ ∃ u, Second π f u := by
  intro π f hd hne
  obtain ⟨P,hp,_,B,b⟩ := h.all_points r π
  refine ⟨fun _ hu => b.scalar s d hp hd hne hu, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨T, ht⟩ := B.realizes f
  obtain ⟨Z, hz⟩ := B.realizes u
  apply no_second_lift_big (Z := Z) big s d fin hp (b.critical s d hp ht hd hne)
  intro i j
  have he : B.RankLE (steps g a m i j) (finrank L P - (j.val+1)) := by
    rw [hp.1]
    exact b i j
  exact he.second (exact_ranks s d hp i j) ht hz hd hu

end ThreePlane.Moving
