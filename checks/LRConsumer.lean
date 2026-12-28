import checks.PartitionConsumer
import ThreeGlobal.ExchangeLR

/-!
# Independent consumer in flag coordinates

Remove the tower notation entirely for the two-row/column cases.
The image contains every permutation of the actual set, including
in degrees zero and one.
-/

noncomputable section
namespace OrdinarySchubert.Partitions.LRCheck

open Equiv ThreePlane.Compute

theorem all_inputs : Correct LR.byPartitions Answer.invalid Answer.zero Answer.positive := by
  rw [show LR.byPartitions = classify from funext fun k => funext fun m => funext (LR.correct k m)]
  exact correct

private theorem full {Ω : Type} {A : Perm Ω → Prop} {d : ℕ}
    (h : Indexed A [(d,1)]) : ∀ p, A p := by
  classical
  generalize he : [(d,1)] = ys at h
  cases h with
  | point => contradiction
  | @step Ω I Λ _ _ j _ Q xs old lo hi e image =>
    obtain ⟨uu,rfl⟩ := List.cons.inj he
    obtain ⟨_,rfl⟩ := Prod.mk.inj uu
    cases old with
    | point one all =>
      obtain ⟨i,hi⟩ := one
      let f : Λ → Ω := fun a => e.symm (i,⟨{a},Finset.card_singleton _⟩)
      have ef (a : Λ) : (e (f a)).2.val = {a} := by simp [f]
      have inj : Function.Injective f := by
        intro a b ha
        have eq := (ef a).symm.trans (congrArg (fun z => (e z).2.val) ha)
        rw [ef] at eq
        simpa using eq
      have sur : Function.Surjective f := by
        intro x
        obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (e x).2.property
        exact ⟨a,e.injective (Prod.ext ((hi _).trans (hi _).symm)
          (Subtype.ext ((ef _).trans ha.symm)))⟩
      let g := Equiv.ofBijective f ⟨inj,sur⟩
      intro p
      let σ := (g.trans p).trans g.symm
      refine (image p).mpr ⟨1,all 1,fun _ => σ,fun x => ⟨(hi _).trans (hi _).symm,?_⟩⟩
      obtain ⟨a,rfl⟩ := g.surjective x
      have a₁ : (e (g a)).2.val = {a} := ef a
      have a₂ : (e (p (g a))).2.val = {σ a} := by
        rw [show p (g a) = g (σ a) by simp [σ]]
        exact ef _
      intro u
      rw [a₁,a₂,Finset.mem_singleton,Finset.mem_singleton,σ.injective.eq_iff]

variable (K : Type) [Field K] [CharZero K] {k m d : ℕ} {l : List (List ℕ)}

theorem solutions (v : Fits k m l) (h : LR.byPartitions k m l = Pieri.single d) :
    Finite (Points K k m l) ∧ Nat.card (Points K k m l) = d ∧
    ∀ p, Image K k m l p := by
  obtain ⟨_,fin,zero,one,pos,_⟩ := all_inputs K k m l
  refine ⟨fin v,?_⟩
  unfold Pieri.single at h
  split at h
  next hz =>
    have z := ((zero.mp h).2)
    refine ⟨hz ▸ Nat.card_eq_zero.mpr (.inl z),fun p => ⟨1,fun x => isEmptyElim x⟩⟩
  split at h
  next ho =>
    obtain ⟨_,_,size,ind⟩ := (pos _ _).mp h
    cases ind with
    | point _ all => exact ⟨size.trans ho.symm,all⟩
  obtain ⟨_,_,size,ind⟩ := (pos _ _).mp h
  exact ⟨size,full ind⟩

theorem rows (v : Fits 2 m l) :
    Finite (Points K 2 m l) ∧ Nat.card (Points K 2 m l) =
      LR.fastCount (l.map fun u => u[0]?.getD 0 - u[1]?.getD 0) ∧
      ∀ p, Image K 2 m l p :=
  solutions K v (LR.rows_answer v)

theorem columns (v : Fits k 2 l) :
    Finite (Points K k 2 l) ∧ Nat.card (Points K k 2 l) =
      LR.fastCount (l.map fun u => u.count 1) ∧ ∀ p, Image K k 2 l p :=
  solutions K v (LR.columns_answer v)

#print axioms all_inputs
#print axioms rows
#print axioms columns
#print axioms LR.jump
#print axioms LR.tableaux
#print axioms LR.positive

end OrdinarySchubert.Partitions.LRCheck
