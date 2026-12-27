module

public import ThreeGlobal.BranchCliqueEuler

/-!
# A quotient of the original problem with the Euler table

When the first change is bijective on the solutions, compose it with a
unique face map. The Euler table holds directly for the original solution
and the resulting face.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {H P U R T V : Packet ι n L} {a b r t d : VectorZ ι n}
    [Fintype ι]

variable {f : Fiber ar r → Fiber ar t} {X Y Z : Fiber ar r}
    [CharZero K] [IsAlgClosed L]

theorem Reduction.tables (u : Reduction K ar r b t f) (e : Edge b X Y) :
    let a := rk (X.val ⊓ (f X).val)
    let d := shift (f X).val (f Y).val
    CliqueEuler r t a ∧ CliqueEuler r (t-d) (a-d) ∧ CliqueEuler r (t+d) a := by
  have h := X.balanced u.source.zero
  have p := Y.balanced u.source.zero
  have hT := (f X).property.2.trans (f Y).property.2.symm
  have edge := exchange_distance u.source.free h p (u.at_edge e) (u.at_edge e.symm)
    (u.uniform X Y) hT
  have tab := Window.clique_euler u.source.free h p
    (Y.property.2.trans X.property.2.symm) (u.at_edge e).cuts
  dsimp only at tab ⊢
  rw [← cut_rk (H := X.val) (T := (f X).val) rfl rfl,← edge,
    X.property.2,(f X).property.2] at tab
  exact tab

theorem Reduction.face_table (u : Reduction K ar r b t f) (e : Edge b X Y)
    (w : Way) (h : Edge d (f X) (f Y)) :
    CliqueEuler r (w.dimension t d) (rk (X.val ⊓ (w.cut h).val)) := by
  obtain ⟨l,k⟩ := exchange_face_ranks u.source.free (X.balanced u.source.zero)
    (Y.balanced u.source.zero) (u.at_edge e) (u.at_edge e.symm)
  obtain ⟨lo,up⟩ := (u.tables e).2
  rw [show shift (f X).val (f Y).val = d from h] at lo up l
  cases w with
  | lower =>
    change CliqueEuler r (t-d) (rk (X.val ⊓ ((f X).val ⊓ (f Y).val)))
    rwa [l]
  | upper =>
    change CliqueEuler r (t+d) (rk (X.val ⊓ ((f X).val ⊔ (f Y).val)))
    rwa [k]

/-- Retain the incidence with each of the defining faces of the quotient. -/
theorem clique_with_cuts (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (w : Way) (h : ∀ X : Fiber ar r, ∃! A, w.inc b X A) :
    ∃ f : Fiber ar r → Fiber ar (w.dimension r b), CliqueMap K ar r b (w.dimension r b) f ∧
      ∀ X Y : Fiber ar r, ∀ e : Edge b X Y, f X = w.cut e := by
  choose f hf he using fun X => (show ∃ A, w.inc b X A ∧ ∀ B, w.inc b X B → B = A from h X)
  have unique (X : Fiber ar r) (A) (hx : w.inc b X A) : A = f X := he X A hx
  refine ⟨f,⟨w.problem q iso,?_,?_,?_⟩,fun _ _ e => (unique _ _ (w.inc_cut e)).symm⟩
  · intro g X
    exact (unique _ _ ((w.inc_move g _ _).mpr (hf X))).symm
  · intro A
    obtain ⟨X,Y,e,rfl⟩ := w.occurs q m iso A
    exact ⟨X,(unique _ _ (w.inc_cut e)).symm⟩
  intro X Y
  constructor
  · intro eq
    by_cases ne : X = Y
    · exact Or.inl ne
    obtain ⟨e,_⟩ := w.linked q m (hf X) (by rw [eq]; exact hf Y) ne
    exact Or.inr e
  rintro (rfl|e)
  · rfl
  exact (unique _ _ (w.inc_cut e)).symm.trans
    ((w.cut_symm e).trans (unique _ _ (w.inc_cut e.symm)))

theorem CliqueMap.uniform (u : CliqueMap K ar r b t f) (q : Problem K ar r)
    (X Y : Fiber ar r) : rk (X.val ⊓ (f X).val) = rk (Y.val ⊓ (f Y).val) := by
  obtain ⟨g,rfl⟩ := q.orbit X Y
  rw [u.equivariant,action_val,action_val,← map_inf,rk_move]

theorem Problem.complete_drop_euler [IsAlgClosed K] (q : Problem K ar r)
    (m : Minimum ar r b) (complete : ¬ Missing b Z) :
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f ∧
      ∀ X, CliqueEuler r t (rk (X.val ⊓ (f X).val)) := by
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  rcases u.dichotomy m with h|⟨d,i⟩
  · refine ⟨t,f,⟨u.target,u.equivariant,u.onto,h⟩,fun X => ?_⟩
    obtain ⟨Y,e⟩ := m.neighbor q X
    exact (u.tables e).1
  have rect := (u.target.orbital d).rectangular u.target i.iso
  obtain ⟨w,k⟩ := unique_at_clique u.target i.nearest i.iso rect (i.complete complete)
  obtain ⟨g,v,cut⟩ := clique_with_cuts u.target i.nearest i.iso w k
  refine ⟨_,_,u.compose i v,fun X => ?_⟩
  obtain ⟨Y,e⟩ := m.neighbor q X
  have h := (i.edges _ _).mp e
  rw [Function.comp_apply,cut _ _ h]
  exact u.face_table e w h

end ThreePlane.Exchange
