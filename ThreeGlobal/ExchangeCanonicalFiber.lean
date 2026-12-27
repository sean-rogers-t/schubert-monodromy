module

public import ThreeGlobal.ExchangeGridFlags
public import ThreeGlobal.ExchangeNormalizerIndex

/-!
# Coordinate changes on a supported fiber intertwine the local actions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {Γ X Y : Type} {h : H →* Perm J} {a : I ≃ J}
  {ys : List (ℕ × ℕ)} {v : J → J → ℕ}

theorem Exact.fiber_same {α : Perm Λ →* Perm Y} {β : Perm Γ →* Perm X}
    {d : Ω ≃ J × X} {e : Ω ≃ I × Y} {i : I} {c : X ≃ Y}
    (s : Exact π q α e ⊥) (t : Exact π h β d ⊥)
    (hc : ∀ x, e (d.symm (a i,x)) = (i,c x)) : SameAction β α c := by
  constructor
  · intro p
    obtain ⟨g,hg⟩ := t.backward 1 (fun _ => p) (constant_bot _)
    obtain ⟨δ,σ,_,act⟩ := s.forward g
    refine ⟨σ i,fun x => ?_⟩
    have eq := act.apply (d.symm (a i,x))
    have eq' := hg (a i) x
    rw [map_one,Perm.one_apply] at eq'
    rw [d.eq_symm_apply.mpr eq',hc,hc] at eq
    exact (Prod.mk.inj eq).2
  intro p
  obtain ⟨g,hg⟩ := s.backward 1 (fun _ => p) (constant_bot _)
  obtain ⟨δ,σ,_,act⟩ := t.forward g
  refine ⟨σ (a i),fun x => ?_⟩
  have eq (y) : e (π g (d.symm (a i,y))) = (i,α p (c y)) := by
    rw [hg.apply,hc,map_one,Perm.one_apply]
  have fix : h δ (a i) = a i := by
    have same := act (a i) x
    have back := hc (c.symm (α p (c x)))
    rw [c.apply_symm_apply] at back
    rw [e.injective ((eq x).trans back.symm),d.apply_symm_apply] at same
    exact (Prod.mk.inj same.symm).1
  have step := act (a i) x
  rw [fix] at step
  have goal := eq x
  rw [d.eq_symm_apply.mpr step,hc] at goal
  exact (Prod.mk.inj goal).2

theorem congr_letters (a : Λ ≃ Γ) (j : ℕ) :
    ∃ f : Subsets Λ j ≃ Subsets Γ j, SameAction (subsetAction Λ j) (subsetAction Γ j) f ∧
      ∀ x y, Johnson.dist (f x) (f y) = Johnson.dist x y := by
  let f : Subsets Λ j ≃ Subsets Γ j := a.finsetCongr.subtypeEquiv
    (fun s => by rw [finsetCongr_apply,card_map])
  have go (p : Perm Λ) (s : Subsets Λ j) :
      f (subsetAction Λ j p s) = subsetAction Γ j (a.permCongr p) (f s) := by
    apply Subtype.ext
    change (s.val.map p.toEmbedding).map a.toEmbedding =
      (s.val.map a.toEmbedding).map (a.permCongr p).toEmbedding
    rw [map_map,map_map]
    refine congrArg (fun t => s.val.map t) (Function.Embedding.ext fun x => ?_)
    change a (p x) = a.permCongr p (a x)
    rw [permCongr_apply,symm_apply_apply]
  refine ⟨f,⟨fun p => ⟨_,go p⟩,?_⟩,?_⟩
  · intro p
    obtain ⟨q,rfl⟩ := a.permCongr.surjective p
    exact ⟨q,go q⟩
  intro x y
  change (x.val.map a.toEmbedding \ y.val.map a.toEmbedding).card = (x.val \ y.val).card
  rw [card_sdiff,← map_inter,card_map,card_map,card_sdiff]

end ThreePlane.Exchange.Wreath
