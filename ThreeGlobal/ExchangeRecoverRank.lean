module

public import ThreeGlobal.ExchangeRecoverLabels

/-!
# Global ordered-pair rank of a full tower
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Finset Letters

variable {G Q Ω I Λ : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {j : ℕ} {d : Ω ≃ I × Subsets Λ j} [Fintype Λ]

namespace PairLabel

variable [Nonempty I]

theorem onto [DecidableEq Λ] (d : Ω ≃ I × Subsets Λ j) (q : Q →* Perm I)
    (hi : 2*j ≤ Fintype.card Λ) : Function.Surjective (code d q) := by
  rintro (t|u)
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨X,Y,h⟩ := subset_intersection_occurs hi t.castSucc
    let p := (d.symm (i,X),d.symm (i,Y))
    have inside : internal d p := by
      refine ⟨fibers_pair.mpr rfl,fun eq => ?_⟩
      obtain rfl : X = Y := (Prod.mk.inj (d.symm.injective eq)).2
      rw [inter_self,X.prop] at h
      exact t.isLt.ne h.symm
    refine ⟨p,?_⟩
    rw [code,dite_eq_left inside,Sum.inl.injEq,Fin.ext_iff]
    change ((d (d.symm (i,X))).2.val ∩ (d (d.symm (i,Y))).2.val).card = t.val
    rw [d.apply_symm_apply,d.apply_symm_apply]
    exact h
  obtain ⟨⟨i,k⟩,rfl⟩ := Quotient.mk_surjective u
  obtain ⟨X,_,_⟩ := subset_intersection_occurs hi (0 : Fin (j+1))
  let p := (d.symm (i,X),d.symm (k,X))
  have outside : ¬ internal d p := fun h =>
    h.2 (congrArg d.symm (Prod.ext (fibers_pair.mp h.1) rfl))
  refine ⟨p,?_⟩
  rw [code,dite_eq_right outside,Sum.inr.injEq]
  simp [p]

def equiv [DecidableEq Λ] (s : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (hi : 2*j ≤ Fintype.card Λ) :
    Quotient (allPairs π) ≃ Fin j ⊕ Quotient (allPairs q) := by
  let f : Quotient (allPairs π) → Fin j ⊕ Quotient (allPairs q) :=
    Quotient.lift (code d q) (fun u v h => (code_iff s trans u v).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    exact Quotient.inductionOn₂ x y fun u v e => Quotient.sound ((code_iff s trans u v).mpr e)
  intro u
  obtain ⟨p,hp⟩ := onto d q hi u
  exact ⟨Quotient.mk _ p,hp⟩

end PairLabel

theorem Exact.rankAll_step [Finite I] [Nonempty I] (s : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (hi : 2*j ≤ Fintype.card Λ) :
    rankAll π = j + rankAll q := by
  classical
  rw [rankAll,Nat.card_congr (PairLabel.equiv s trans hi),Nat.card_sum,Nat.card_fin,rankAll]

def offDiagonal (xs : List (ℕ × ℕ)) := (xs.map Prod.snd).sum

theorem Tower.rank {xs : List (ℕ × ℕ)} (t : Tower π xs) :
    rankAll π = offDiagonal xs + 1 := by
  induction t with
  | @point G Ω _ π one =>
    obtain ⟨x,hx⟩ := one
    have only (z : Quotient (allPairs π)) : z = Quotient.mk _ (x,x) := by
      induction z using Quotient.inductionOn with
      | _ p => exact congrArg (Quotient.mk _) (Prod.ext (hx p.1) (hx p.2))
    let e : Quotient (allPairs π) ≃ Unit := ⟨fun _ => (),fun _ => Quotient.mk _ (x,x),
      fun z => (only z).symm,fun _ => rfl⟩
    rw [rankAll,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_unit]
    rfl
  | layer prev _ hi s ih =>
    have := prev.full.nonempty
    rw [s.rankAll_step prev.full.transitive hi,ih,offDiagonal,offDiagonal,
      List.map_cons,List.sum_cons,Nat.add_assoc]

theorem Tower.orbit_count {xs : List (ℕ × ℕ)} (t : Tower π xs) :
    pairRank π ⊤ = offDiagonal xs + 1 := (pairRank_top _).trans t.rank

end ThreePlane.Exchange.Wreath
