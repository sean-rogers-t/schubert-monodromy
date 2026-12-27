module

public import ThreeGlobal.ExchangeRecoverSix

/-!
# Why the raw pair-orbit relation and partition lattice are insufficient

The symmetric action on the two-subsets of four letters and the
independent permutations of three pairs induce the same relation
on ordered pairs. Their invariant partitions agree as well. Their
permutation images are different. This does not compare orbitals
ordered by actual geometric distances.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Realize

variable {Ω I Y : Type}

theorem natural_wreath_orbit (e : Ω ≃ I × Y) (x y z w : Ω) :
    PairOrbit (wreath (MonoidHom.id (Perm I)) (MonoidHom.id (Perm Y)))
      (e x) (e y) (e z) (e w) ↔
    ((e x).1 = (e y).1 ↔ (e z).1 = (e w).1) ∧ (x = y ↔ z = w) := by
  rw [wreath_orbit natural_moves]
  simp only [natural_orbit]
  have eq (a b : Ω) : a = b ↔ (e a).1 = (e b).1 ∧ (e a).2 = (e b).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  rw [eq x y,eq z w]
  tauto

theorem tower_natural [Fintype Ω] (size : 2 ≤ Fintype.card Ω) :
    Tower (MonoidHom.id (Perm Ω)) [(Fintype.card Ω,1)] := by
  have e : SameAction (MonoidHom.id (Perm Ω)) (subsetAction Ω 1) (singletons Ω) :=
    SameAction.of_equivariant (fun p x => Subtype.ext (Finset.map_singleton p.toEmbedding x).symm)
  exact (tower_subset (j := 1) (by decide) size).transfer e.symm

namespace Six

abbrev letterAction := subsetAction (Fin 4) 2
abbrev pairAction := wreath (MonoidHom.id (Perm First)) (MonoidHom.id (Perm Bool))

theorem orbitals : PairData letterAction pairAction code := by
  intro x y z w
  have h (a b : Points) : (a.val ∩ b.val).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq a.prop
  have hx := h x y
  have hz := h z w
  exact (subset_pair_iff x y z w).trans ((show
      (x.val ∩ y.val).card = (z.val ∩ w.val).card ↔
      ((code x).1 = (code y).1 ↔ (code z).1 = (code w).1) ∧ (x = y ↔ z = w) by
    rw [block_iff,block_iff,← inter_two,← inter_two]
    omega).trans (natural_wreath_orbit code x y z w).symm)

theorem letters : Tower letterAction [(4,2)] := by
  have t := tower_subset (Λ := Fin 4) (j := 2) (by decide) (by decide)
  rwa [Fintype.card_fin] at t

theorem pairs : Tower pairAction [(2,1),(3,1)] := by
  have b := tower_natural (Ω := First) (by rw [first_size]; decide)
  have s := (wrap_iff.mp (wreath_wrap (MonoidHom.id (Perm First))
    (MonoidHom.id (Perm Bool)))).singletons
  have h := Tower.layer b (by decide) (by decide) s
  rwa [first_size,Fintype.card_bool] at h

theorem incompatible : ¬∃ e, SameAction letterAction pairAction e := by
  rintro ⟨e,h⟩
  have := letters.unique_of_same pairs h
  contradiction

/-- Even with labels identified by a bijection, the complete pair-orbit
equivalence relation and all invariant partitions leave an ambiguity. -/
theorem ambiguity :
    Full letterAction ∧ Full pairAction ∧ PairData letterAction pairAction code ∧
    (∀ S, Invariant letterAction (S.comap code) ↔ Invariant pairAction S) ∧
    ¬∃ e, SameAction letterAction pairAction e :=
  ⟨letters.full,pairs.full,orbitals,orbitals.invariant_iff,incompatible⟩

end Six

end ThreePlane.Exchange.Wreath
