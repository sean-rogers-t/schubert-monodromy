module

public import ThreeGlobal.ExchangeExampleLabels

/-!
# The action on the simultaneous family

A permutation of the ordered columns is realized by one flag-field
automorphism for every level j. Conversely the action at level one,
together with containment of planes, determines every other level.
This also works at the middle level where taking complements could
otherwise give an extra permutation.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Module Matrix Equiv Letters
open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place

variable {K L : Type} [Field K] [Field L] [Algebra K L] {N : ℕ} {u : Data N L}

abbrev Family (K : Type) [Field K] (N : ℕ) :=
  ∀ j, j ≤ N → Sol K N j ≃ Subsets (Fin N) j

structure Compatible (e : Family K N) : Prop where
  incidence : ∀ (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (P : Sol K N i) (Q : Sol K N j),
    P.val ≤ Q.val ↔ (e i hi P).val ⊆ (e j hj Q).val
  lifts : ∀ p : Perm (Fin N), ∃ σ : GroupOver K N, ∀ (j : ℕ) (hj : j ≤ N) (P : Sol K N j),
    e j hj (act K N j σ P) = subsetAction (Fin N) j p (e j hj P)

theorem Data.Free.family [CharZero K] [IsAlgClosed L] (h : u.Free K) :
    ∃ e : Family K N, Compatible e := by
  obtain ⟨x,hi,hm,hfix⟩ := h.flags
  obtain ⟨f,hf,hg⟩ := lift_entries hi
  have aux (j : ℕ) (hj : j ≤ N) :
      ∃ e : Sol K N j ≃ Subsets (Fin N) j,
        ∀ P, fieldImage f P.val = plane u.A u.B (e P).val := by
    obtain ⟨b,hb⟩ := flag_equiv (shape hj) f hf hg
    obtain ⟨c,hc⟩ := level_equiv hj h.joint h.distinct hm
    exact ⟨b.trans c,fun P => (hb P).symm.trans (hc (b P))⟩
  choose e he using aux
  refine ⟨e,?_,?_⟩
  · intro i j h₁ h₂ P Q
    rw [← image_le_iff f,he,he,h.joint.plane_le]
  intro p
  obtain ⟨τ,m⟩ := h.permute p
  obtain ⟨σ,hs⟩ := descend_coordinates f x hf τ (hfix τ m.fixed_entries)
  refine ⟨σ,fun j hj P => ?_⟩
  apply Subtype.ext
  apply h.joint.plane_injective
  rw [← he]
  change fieldImage f (conjugatePlane σ P.val) =
    plane u.A u.B ((e j hj P).val.map p.toEmbedding)
  rw [← image_conjugate f σ τ hs,he,m.move_plane h.joint]

theorem family (K : Type) [Field K] [CharZero K] (N : ℕ) :
    ∃ e : Family K N, Compatible e := by
  obtain ⟨L,_,_,_,u,h⟩ := Data.exists_free K N
  exact h.family

private def singletonEquiv (N : ℕ) : Fin N ≃ Subsets (Fin N) 1 := by
  let f : Fin N → Subsets (Fin N) 1 := fun i => ⟨{i},Finset.card_singleton i⟩
  refine Equiv.ofBijective f ⟨fun i j h => Finset.singleton_inj.mp (congrArg Subtype.val h),?_⟩
  intro s
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp s.property
  exact ⟨i,Subtype.ext hi.symm⟩

theorem Compatible.induced {e : Family K N} (h : Compatible e) (hn : 1 ≤ N) (σ : GroupOver K N) :
    ∃ p : Perm (Fin N), ∀ (j : ℕ) (hj : j ≤ N) (P : Sol K N j),
      e j hj (act K N j σ P) = subsetAction (Fin N) j p (e j hj P) := by
  let b := (singletonEquiv N).trans (e 1 hn).symm
  let p := (b.trans (act K N 1 σ)).trans b.symm
  have ep (i : Fin N) : b (p i) = act K N 1 σ (b i) := b.apply_symm_apply _
  have ei (i : Fin N) : (e 1 hn (b i)).val = {i} :=
    congrArg Subtype.val ((e 1 hn).apply_symm_apply (singletonEquiv N i))
  have mem (j) (hj : j ≤ N) (P : Sol K N j) (i) :
      i ∈ (e j hj P).val ↔ (b i).val ≤ P.val := by
    rw [h.incidence 1 j hn hj,ei,Finset.singleton_subset_iff]
  refine ⟨p,fun j hj P => ?_⟩
  apply Subtype.ext
  apply Finset.ext
  intro i
  obtain ⟨a,rfl⟩ := p.surjective i
  rw [subsetAction_apply,mem_subsetPerm,p.symm_apply_apply,mem,mem,ep]
  change conjugatePlane σ (b a).val ≤ conjugatePlane σ P.val ↔ (b a).val ≤ P.val
  constructor
  · intro le v hv
    have hv' : σ ∘ v ∈ conjugatePlane σ (b a).val := by
      rw [mem_conjugatePlane]
      simpa using hv
    have h' : σ ∘ v ∈ conjugatePlane σ P.val := le hv'
    rw [mem_conjugatePlane] at h'
    simpa using h'
  exact fun le => Submodule.map_mono le

theorem Compatible.same {e : Family K N} (h : Compatible e) (hn : 1 ≤ N) {j : ℕ} (hj : j ≤ N) :
    SameAction (act K N j) (subsetAction (Fin N) j) (e j hj) := by
  constructor
  · intro σ
    obtain ⟨p,hp⟩ := h.induced hn σ
    exact ⟨p,hp j hj⟩
  intro p
  obtain ⟨σ,hσ⟩ := h.lifts p
  exact ⟨σ,hσ j hj⟩

end ThreePlane.Exchange.Four
