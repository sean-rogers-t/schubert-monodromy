module

public import ThreeGlobal.ExchangeWreathChain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Product of the signs of the letter permutations

This character is defined on the acting group by its image on the
fibers. Faithfulness is required of the letter action on one fiber,
not of the full group or its projection to the base.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G H I J Λ X : Type} [Group G] [Group H] [Fintype J] [Nonempty X]
  [Fintype Λ] [DecidableEq Λ]
  {q : G →* Perm I} {h : H →* Perm J} {α : Perm Λ →* Perm X}
  {d : I ≃ J × X} {B : Setoid J} {g : G} {δ : H} {σ : J → Perm Λ}

def Transport.sign (tr : Transport q h α d B) (g : G) : ℤˣ :=
  ∏ i, Perm.sign ((tr.forward g).choose_spec.choose i)

theorem Transport.sign_eq (tr : Transport q h α d B) (faith : Function.Injective α)
    (s : Sends q h α d g δ σ) : tr.sign g = ∏ i, Perm.sign (σ i) := by
  apply prod_congr rfl
  intro i _
  exact congrArg Perm.sign (faith (((tr.forward g).choose_spec.choose_spec.2 i).same (s i)).2)

def Transport.character (tr : Transport q h α d B) (faith : Function.Injective α) :
    G →* ℤˣ where
  toFun := tr.sign
  map_one' := by
    have s : Sends q h α d 1 1 (fun _ => 1) := by
      intro i
      rw [map_one,Perm.one_apply]
      exact At.one
    rw [tr.sign_eq faith s]
    simp
  map_mul' := by
    intro g k
    obtain ⟨δ,σ,_,s⟩ := tr.forward g
    obtain ⟨ε,τ,_,t⟩ := tr.forward k
    have v : Sends q h α d (g*k) (δ*ε) (fun i => σ (h ε i) * τ i) := by
      intro i
      rw [map_mul,Perm.mul_apply]
      exact (s _).mul (t _)
    rw [tr.sign_eq faith v,tr.sign_eq faith s,tr.sign_eq faith t]
    simp only [map_mul,prod_mul_distrib]
    rw [Equiv.prod_comp (h ε) (fun j => Perm.sign (σ j))]

/-- An involution acting pointwise on each preserved family has positive
character. The two factors from a pair of exchanged families cancel. -/
theorem Transport.sign_one (tr : Transport q h α d B) (faith : Function.Injective α)
    (inv : Function.Involutive (q g))
    (fix : ∀ i, (fibers d).r i (q g i) → q g i = i) : tr.sign g = 1 := by
  obtain ⟨δ,σ,_,s⟩ := tr.forward g
  have undo (i : J) : h δ (h δ i) = i ∧ σ (h δ i) * σ i = 1 := by
    have t : At q α d (g*g) i i 1 := by
      intro x
      rw [map_mul,Perm.mul_apply,inv,d.apply_symm_apply,map_one,Perm.one_apply]
    obtain ⟨eq,u⟩ := ((s _).mul (s i)).same t
    exact ⟨eq,faith u⟩
  have point (i : J) (hi : h δ i = i) : σ i = 1 := by
    apply faith
    rw [map_one]
    apply Perm.ext
    intro x
    have eq := fix (d.symm (i,x)) (by rw [(s i).apply,fibers_pair,hi])
    rw [(s i).apply,hi] at eq
    exact (Prod.mk.inj (d.symm.injective eq)).2
  rw [tr.sign_eq faith s]
  apply prod_involution (fun i _ => h δ i)
  · intro i _
    rw [mul_comm,← map_mul,(undo i).2,map_one]
  · intro i _ ne eq
    exact ne (by rw [point i eq,map_one])
  · exact fun _ _ => mem_univ _
  exact fun i _ => (undo i).1

theorem Exact.sign_swap [Nonempty J] [Nontrivial Λ] (stage : Exact q h α d ⊥)
    (faith : Function.Injective α) : ∃ g, stage.transport.sign g = -1 := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty J)
  obtain ⟨u,v,ne⟩ := exists_pair_ne Λ
  let σ (j : J) := if j = i then swap u v else 1
  obtain ⟨g,s⟩ := stage.backward 1 σ (constant_bot _)
  refine ⟨g,?_⟩
  rw [stage.transport.sign_eq faith s,prod_eq_single i]
  · simp [σ,Perm.sign_swap ne]
  · intro j _ neq
    simp [σ,neq]
  exact fun bad => (bad (mem_univ _)).elim

/-- Generating the image suffices even for a nonfaithful acting group. -/
def Generates (q : G →* Perm I) (S : Set G) : Prop :=
  ∀ g, ∃ k ∈ Subgroup.closure S, q g = q k

theorem generates_of_closure {S : Set G} (gen : Subgroup.closure S = ⊤) :
    Generates q S := fun g => ⟨g,by rw [gen]; exact Subgroup.mem_top _,rfl⟩

theorem Exact.negative_generator [Nonempty J] [Nontrivial Λ] (stage : Exact q h α d ⊥)
    (faith : Function.Injective α) {S : Set G} (gen : Generates q S) :
    ∃ g ∈ S, stage.transport.sign g ≠ 1 := by
  by_contra bad
  have pos (g : G) (hg : g ∈ S) : stage.transport.sign g = 1 :=
    Classical.byContradiction fun ne => bad ⟨g,hg,ne⟩
  let χ := stage.transport.character faith
  have all (k : G) (hk : k ∈ Subgroup.closure S) : χ k = 1 := by
    induction hk using Subgroup.closure_induction with
    | mem g hg => exact pos g hg
    | one => exact map_one _
    | mul g k _ _ u v => rw [map_mul,u,v,one_mul]
    | inv g _ u => rw [map_inv,u,inv_one]
  obtain ⟨g,neg⟩ := stage.sign_swap faith
  obtain ⟨k,hk,eq⟩ := gen g
  obtain ⟨δ,σ,_,s⟩ := stage.forward g
  have t : Sends q h α d k δ σ := fun i x => by rw [← eq,s i]
  have pk : stage.transport.sign k = 1 := all k hk
  rw [stage.transport.sign_eq faith s] at neg
  rw [stage.transport.sign_eq faith t] at pk
  exact (show (-1 : ℤˣ) ≠ 1 by decide) (neg.symm.trans pk)

theorem Exact.moving_generator [Nonempty J] [Nontrivial Λ] (stage : Exact q h α d ⊥)
    (faith : Function.Injective α) {S : Set G} (gen : Generates q S)
    (inv : ∀ g ∈ S, Function.Involutive (q g)) :
    ∃ g ∈ S, ∃ i, (fibers d).r i (q g i) ∧ q g i ≠ i := by
  obtain ⟨g,hg,neg⟩ := stage.negative_generator faith gen
  refine ⟨g,hg,?_⟩
  by_contra bad
  exact neg (stage.transport.sign_one faith (inv g hg)
    (fun i r => Classical.byContradiction fun ne => bad ⟨i,r,ne⟩))

end ThreePlane.Exchange.Wreath
