module

public import ThreeGlobal.ExchangeBitsOptimal

/-!
# An optimal fixed list matches the adaptive lower bound
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {B C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

open Module

variable {E : Type} [Field E] {n : ℕ} (V : Ω → Submodule E (Fin n → E))

theorem SharpTests.tree {m : ℕ} (h : SharpTests V π m)
    (lower : ∀ (R : Type) (tree : QueryTree (Tests Ω) ℕ R),
      (∀ u : pairRanks V, tree.run (query V u.val) = tree.run (query V 1) →
        ∃ g, π g = u.val) → m ≤ (tree.path (query V 1)).length) :
    SharpTree V π m := by
  obtain ⟨S,size,good,tests,_⟩ := h.1
  let ts := S.toList
  let accept := fun l : List ℕ => decide (l = ts.map (query V 1))
  refine ⟨⟨QueryTree.collect ts accept,ts,S.length_toList.trans size,S.nodup_toList,
    fun t ht => good t (Finset.mem_toList.mp ht),QueryTree.collect_path _ _,?_⟩,lower⟩
  intro u
  rw [QueryTree.collect_run,tests,and_iff_right u.prop]
  simp only [accept,decide_eq_true_eq,List.map_inj_left,ts,Finset.mem_toList]

theorem ask_all {σ : Perm Ω} (all : AllIntersections V σ) (t : Tests Ω) :
    query V σ t = query V 1 t := by
  obtain ⟨x,y,z⟩ := t
  have a := all {x,y,z}
  rw [iInf_insert (f := fun x => V (σ x)),iInf_insert (f := V),
    iInf_pair (f := fun x => V (σ x)),iInf_pair (f := V),← inf_assoc,← inf_assoc] at a
  exact a

theorem Tower.optimal (a : Tower π xs) (pairs : pairClosure π = pairRanks V)
    (test : ∀ σ, ((∃ g, π g = σ) ↔ RankTest V σ) ∧
      ((∃ g, π g = σ) ↔ AllIntersections V σ)) :
    SharpTests V π (mirrorCount xs) ∧ SharpTree V π (mirrorCount xs) := by
  obtain ⟨B,hB,hc,f,h⟩ := a.table V pairs (fun σ => (test σ).1)
    (fun g => ask_all V ((test _).2.mp ⟨g,rfl⟩))
  have sub : π.range ≤ pairRanks V := by rw [← pairs]; exact range_le_pairClosure _
  have opt := h.optimal sub
  rw [← hc]
  exact ⟨opt,opt.tree V (fun _ t => h.adaptive t)⟩

end ThreePlane.Exchange.Wreath
