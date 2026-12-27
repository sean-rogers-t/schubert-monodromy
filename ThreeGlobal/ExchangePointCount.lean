module

public import ThreeGlobal.ExchangeRecover
public import ThreeGlobal.ExchangeDecodeBase
public import ThreeGlobal.ExchangeWreathTransverse

/-!
# Fixed points of a point stabilizer

In a full imprimitive product, independent motion in a different
fiber excludes every point of that fiber. In the source fiber itself
one gets just the points fixed by the local point stabilizer.
For subset actions the only possible extra point is the complement.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Ω Q I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω}
    {q : Q →* Perm I} {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y}
    {xs : List (ℕ × ℕ)}

/-- The base need not be transitive. Full independent local motion suffices. -/
theorem Exact.fixed_point_iff [Nontrivial Y] (stage : Exact π q α e ⊥)
    (moves : ∀ s t, ∃ p, α p s = t) (x y : Ω) :
    (∀ g, π g x = x → π g y = y) ↔
      (e x).1 = (e y).1 ∧ ∀ p, α p (e x).2 = (e x).2 → α p (e y).2 = (e y).2 := by
  obtain ⟨⟨i,s⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨⟨k,t⟩,rfl⟩ := e.symm.surjective y
  rw [e.apply_symm_apply,e.apply_symm_apply]
  constructor
  · intro fix
    constructor
    · change i = k
      by_contra ne
      obtain ⟨v,hv⟩ := exists_ne t
      obtain ⟨p,rfl⟩ := moves t v
      obtain ⟨g,hg,off⟩ := stage.isolate k p
      have he := fix g (off i (Ne.symm ne) s)
      rw [hg] at he
      exact hv (Prod.mk.inj (e.symm.injective he)).2
    intro p hp
    obtain ⟨g,hg⟩ := stage.vertical (fun _ => p) (constant_bot _)
    have he := fix g (by rw [hg]; exact congrArg (fun z => e.symm (i,z)) hp)
    rw [hg] at he
    exact (Prod.mk.inj (e.symm.injective he)).2
  rintro ⟨eq,fix⟩ g hg
  change i = k at eq
  subst k
  obtain ⟨δ,σ,_,act⟩ := stage.forward g
  rw [(act i).apply] at hg ⊢
  obtain ⟨base,h⟩ := Prod.mk.inj (e.symm.injective hg)
  exact congrArg e.symm (Prod.ext base (fix _ h))

theorem Exact.fixed_count [Nontrivial Y] (stage : Exact π q α e ⊥)
    (moves : ∀ s t, ∃ p, α p s = t) (x : Ω) :
    Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} =
      Nat.card {t : Y // ∀ p, α p (e x).2 = (e x).2 → α p t = t} := by
  let A := {y : Ω // ∀ g, π g x = x → π g y = y}
  let B := {t : Y // ∀ p, α p (e x).2 = (e x).2 → α p t = t}
  have test := stage.fixed_point_iff moves x
  let f : A → B := fun y => ⟨(e y.val).2,((test y.val).mp y.prop).2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro y z h
      apply Subtype.ext
      apply e.injective
      exact Prod.ext (((test y.val).mp y.prop).1.symm.trans ((test z.val).mp z.prop).1)
        (congrArg Subtype.val h)
    intro t
    refine ⟨⟨e.symm ((e x).1,t.val),(test _).mpr ?_⟩,?_⟩
    · rw [e.apply_symm_apply]
      exact ⟨rfl,t.prop⟩
    · apply Subtype.ext
      change (e (e.symm _)).2 = _
      rw [e.apply_symm_apply]
  exact Nat.card_congr (Equiv.ofBijective f bij)

theorem subset_fixed_count [Fintype Λ] {j : ℕ}
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (s : Subsets Λ j) :
    Nat.card {t : Subsets Λ j //
      ∀ p, subsetAction Λ j p s = s → subsetAction Λ j p t = t} =
      if Fintype.card Λ = 2*j then 2 else 1 := by
  classical
  let A := {t : Subsets Λ j //
    ∀ p, subsetAction Λ j p s = s → subsetAction Λ j p t = t}
  let x : A := ⟨s,fun _ h => h⟩
  have other (z : A) (nz : z ≠ x) : s.valᶜ = z.val.val :=
    fixed_complement hi (fun eq => nz (Subtype.ext eq.symm)) z.prop
  split
  · rename_i bal
    let t : Subsets Λ j := ⟨s.valᶜ,by rw [card_compl,s.prop,bal]; omega⟩
    have ne : t ≠ s := by
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.val.card by rw [s.prop]; exact lo)
      exact fun h => mem_compl.mp (show u ∈ t.val from h.symm ▸ hu) hu
    have fixed (p : Perm Λ) (h : subsetAction Λ j p s = s) : subsetAction Λ j p t = t := by
      apply Subtype.ext
      ext v
      obtain ⟨u,rfl⟩ := p.surjective v
      have a : p u ∈ (subsetAction Λ j p s).val ↔ u ∈ s.val := tracks_subsetAction Λ j p s u
      have b : p u ∈ (subsetAction Λ j p t).val ↔ u ∈ t.val := tracks_subsetAction Λ j p t u
      rw [h] at a
      rw [b]
      change u ∈ s.valᶜ ↔ p u ∈ s.valᶜ
      rw [mem_compl,mem_compl,a]
    apply (Nat.card_eq_two_iff' x).mpr
    exact ⟨⟨t,fixed⟩,fun h => ne (congrArg Subtype.val h),
      fun z nz => Subtype.ext (Subtype.ext (other z nz).symm)⟩
  rename_i unbal
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨x,fun z => ?_⟩
  by_contra ne
  have size := congrArg Finset.card (other z ne)
  rw [card_compl,s.prop,z.val.prop] at size
  omega

/-- A point stabilizer fixes two solutions exactly when the innermost
level is balanced, including the two-letter action. A one-point tower
has no such level. -/
theorem Tower.fixed_count (h : Tower π xs) (x : Ω) :
    Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} =
      if (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false then 2 else 1 := by
  cases h with
  | point one =>
    obtain ⟨z,hz⟩ := one
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨x,fun _ h => h⟩,fun y =>
      Subtype.ext ((hz y.val).trans (hz x).symm)⟩
  | layer _ lo hi stage =>
    have := subset_nontrivial lo hi
    rw [stage.fixed_count subset_transitive,subset_fixed_count lo hi]
    simp

/-- A unit off-diagonal valency detects exactly this extra point.
All outer-level counts have a nontrivial inner degree as a factor. -/
theorem Tower.unit_valency (h : Tower π xs) :
    1 ∈ towerCounts xs ↔
      (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false = true := by
  cases h with
  | point => simp [towerCounts]
  | @layer _ _ _ _ Λ _ _ _ _ _ _ j _ _ _ lo hi _ =>
    simp only [towerCounts,List.mem_append,levelCounts,List.mem_map,List.mem_range,
      List.head?_cons,Option.map_some,Option.getD_some,decide_eq_true_eq]
    constructor
    · rintro (⟨u,_,eq⟩|⟨c,_,eq⟩)
      · rw [mul_eq_one,Nat.choose_eq_one_iff,Nat.choose_eq_one_iff] at eq
        omega
      rw [mul_eq_one,Nat.choose_eq_one_iff] at eq
      omega
    intro bal
    refine Or.inl ⟨j-1,by omega,?_⟩
    rw [show j-1+1 = j by omega,show Fintype.card Λ-j=j by omega,Nat.choose_self,one_mul]

theorem Tower.fixed_count_valency (h : Tower π xs) (x : Ω) :
    Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} =
      if 1 ∈ towerCounts xs then 2 else 1 := by
  rw [h.fixed_count]
  simp only [h.unit_valency]

end ThreePlane.Exchange.Wreath
