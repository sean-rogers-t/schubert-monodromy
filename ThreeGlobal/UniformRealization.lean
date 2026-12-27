module

public import ThreeGlobal.RealizeAll
public import ThreeBridge.SchemeAction

/-!
# A single family of nonempty partitions over every algebraically closed field of characteristic zero
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover Wreath Letters Equiv

variable {Q P I Y : Type} [Group Q] [Group P] {q : Q →* Perm I} {α : P →* Perm Y}
  {j : ℕ}

/-- One proper Grassmannian and one family of nonempty partitions work over all
algebraically closed fields of characteristic zero. -/
def Uniform (π : Q →* Perm I) : Prop :=
  ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
    Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], ∃ e,
      SameAction (geometricAction K n m a) π e

theorem Uniform.transfer {e : I ≃ Y} (u : Uniform q) (h : SameAction q α e) : Uniform α := by
  obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,u⟩ := u
  refine ⟨ι,t,n,m,k,a,s,hk,hm,pos,fun K _ _ _ => ?_⟩
  obtain ⟨_,h'⟩ := u K
  exact ⟨_,h'.trans h⟩

private theorem one_box (K : Type) [Field K] :
    ∃ P : Geo K 2 1 (fun (_ : Unit) (_ : Fin 1) => 1), ∀ Q, Q = P := by
  let g := geometricCell K Unit 2
  let A := flag (g ()) 1
  have ha : Module.finrank _ A = 1 := (flag_dim _ _).trans rfl
  refine ⟨⟨A,ha,?_⟩,?_⟩
  · intro i t
    have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
    subst t
    cases i
    have eq : 1 ≤ Module.finrank (AlgebraicClosure (CellField K Unit 2)) ↥(A ⊓ A) := by rw [inf_idem,ha]
    exact eq
  intro Q
  have hq : 1 ≤ Module.finrank _ ↥(Q.val ⊓ A) := Q.prop.2 () 0
  exact Subtype.ext ((Submodule.eq_of_le_of_finrank_le inf_le_left
    (Q.prop.1.le.trans hq)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right (ha.le.trans hq)))

theorem uniform_point (one : ∃ i : I, ∀ x, x = i) : Uniform q := by
  let a : Unit → Fin 1 → ℕ := fun _ _ => 1
  have s : Shape a 2 1 := ⟨rfl,fun _ _ _ _ => le_rfl,fun _ _ => le_rfl,by simp [a]⟩
  refine ⟨Unit,inferInstance,2,1,1,a,s,by decide,by decide,fun _ => ⟨0,by decide⟩,
    fun K _ _ _ => ?_⟩
  obtain ⟨i,hi⟩ := one
  obtain ⟨P,hP⟩ := one_box K
  let e : Geo K 2 1 a ≃ I := ⟨fun _ => i,fun _ => P,fun X => (hP X).symm,
    fun x => (hi x).symm⟩
  exact ⟨e,fun _ => ⟨1,fun _ => (hi _).symm⟩,fun _ => ⟨1,fun _ => (hi _).symm⟩⟩

theorem Uniform.layer [Fintype I] (u : Uniform α) (inner : Full α)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card I) :
    Uniform (wreath (subsetAction I j) α) := by
  obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,u⟩ := u
  refine ⟨Fin 4 ⊕ ι,inferInstance,_,_,_,_,shape s (by omega : j ≤ Fintype.card I),
    by omega,by unfold width; omega,?_,fun K _ _ _ => ?_⟩
  · rintro (i|i)
    · refine ⟨⟨0,by omega⟩,?_⟩
      rw [parts,Sum.elim_inl,outer]
      split <;> rw [rectangle] <;> dsimp only <;> split <;> omega
    obtain ⟨r,hr⟩ := pos i
    refine ⟨Fin.castAdd (j+j) r,?_⟩
    simpa [parts,pad] using hr
  obtain ⟨_,h⟩ := u K
  obtain ⟨_,hg⟩ := four_extension K s (inner.transfer h.symm) lo hi
  have l := relabel_same (Fintype.equivFin I).symm j
  exact ⟨_,(hg.same.trans (wreath_left l _)).trans (wreath_right _ h)⟩

theorem Uniform.tower (u : Uniform α) (base : Full q) (inner : Full α) :
    Uniform (wreath q α) := by
  induction base generalizing P Y with
  | @point _ _ _ a one =>
    obtain ⟨_,h⟩ := point_wreath (q := a) α one
    exact u.transfer h.symm
  | @layer G Ω H J Λ _ _ _ _ π h r B e prev lo hi inv allowed stage ih =>
    rw [allowed rfl] at stage
    have hπ := (wrap_iff.mpr stage).same
    have full := full_wreath (full_subset lo hi) inner
    have known := ih (u.layer inner lo hi) full
    exact known.transfer ((wreath_left hπ α).trans (wreath_assoc h _ α)).symm

theorem realize_uniform (h : Full q) : Uniform q := by
  let p := MonoidHom.id (Perm Unit)
  have one : ∃ i : Unit, ∀ x, x = i := ⟨(),fun _ => rfl⟩
  have base : Full p := .point one
  obtain ⟨_,e⟩ := wreath_point (α := p) q one
  exact ((uniform_point one).tower h base).transfer e

theorem realize_both (h : Full q) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      Shape a n m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ t, 0 < a i t) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        (∃ e, SameAction (geometricAction K n m a) q e) ∧
        ∃ e, SameAction (incidenceAction K n m a) q e := by
  obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,u⟩ := realize_uniform h
  refine ⟨ι,t,n,m,k,a,s,hk,hm,pos,fun K _ _ _ => ?_⟩
  obtain ⟨e,hg⟩ := u K
  have p : SameAction (incidenceAction K n m a) (geometricAction K n m a)
      (fieldLifts (generic_rows K n m a) s.size) :=
    SameAction.of_equivariant (incidence_equivariant K a s.size)
  exact ⟨⟨e,hg⟩,_,p.trans hg⟩

end ThreePlane.Exchange.Realize
