module

public import ThreeGlobal.ExchangeJohnsonMirror

/-!
# Recognizing letter transpositions from their action on subsets

If three letters can be avoided, no nonidentity action has support
properly contained in that of a transposition. Pulling support inclusions
back through a normalizing permutation avoids any counting of supports.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j : ℕ}

/-- A letter permutation whose action moves only sets moved by a prescribed
swap is either that swap or the identity. -/
theorem support_minimal (lo : 1 ≤ j) (room : j + 3 ≤ Fintype.card Λ)
    (a b : Λ) (p : Perm Λ)
    (fix : ∀ s, subsetAction Λ j (swap a b) s = s → subsetAction Λ j p s = s) :
    p = 1 ∨ p = swap a b := by
  have outside (x : Λ) (xa : x ≠ a) (xb : x ≠ b) : p x = x := by
    by_contra ne
    let T := ((univ.erase a).erase b).erase (p x)
    have sub : ({x} : Finset Λ) ⊆ T := by
      simp [T,xa,xb,Ne.symm ne]
    have size : j ≤ T.card := by
      simp only [T,card_erase_eq_ite,card_univ]
      split_ifs <;> omega
    obtain ⟨s,xs,st,sz⟩ := exists_subsuperset_card_eq sub
      ((card_singleton x).le.trans lo) size
    let u : Subsets Λ j := ⟨s,sz⟩
    have ax : a ∉ s := fun h => (mem_erase.mp (mem_of_mem_erase
      (mem_of_mem_erase (st h)))).1 rfl
    have bx : b ∉ s := fun h => (mem_erase.mp (mem_of_mem_erase (st h))).1 rfl
    have eq := fix u (swap_fixed u (iff_of_false ax bx))
    have px : p x ∈ (subsetAction Λ j p u).val :=
      (tracks_subsetAction Λ j p u x).mpr (xs (mem_singleton_self x))
    rw [eq] at px
    exact (mem_erase.mp (st px)).1 rfl
  have inside (x : Λ) (ne : p x ≠ x) : p x = a ∨ p x = b := by
    by_contra! h
    exact ne (p.injective (outside (p x) h.1 h.2))
  by_cases hit : p a = a
  · have fixed : p b = b := by
      by_contra ne
      have eq := (inside b ne).resolve_right ne
      exact ne (eq.trans (p.injective (hit.trans eq.symm)))
    left
    apply Perm.ext
    intro x
    change p x = x
    by_cases xa : x = a
    · rwa [xa]
    by_cases xb : x = b
    · rwa [xb]
    exact outside x xa xb
  have land := (inside a hit).resolve_left hit
  have back : p b = a := by
    have ne : p b ≠ b := fun e => hit (land.trans (p.injective (e.trans land.symm)))
    exact (inside b ne).resolve_right ne
  right
  apply Perm.ext
  intro x
  rw [swap_apply_def]
  split_ifs with xa xb
  · rwa [xa]
  · rwa [xb]
  exact outside x xa xb

/-- Normalization forces transpositions on letters to correspond to
transpositions. We only need faithfulness and minimal support inclusion. -/
theorem conjugate_swap (lo : 1 ≤ j) (room : j + 3 ≤ Fintype.card Λ)
    (F : Perm (Subsets Λ j))
    (h : SameAction (subsetAction Λ j) (subsetAction Λ j) F)
    {a b : Λ} (ne : a ≠ b) :
    ∃ x y : Λ, x ≠ y ∧ ∀ s,
      F (subsetAction Λ j (swap a b) s) = subsetAction Λ j (swap x y) (F s) := by
  obtain ⟨q,hq⟩ := h.forward (swap a b)
  have faithful := subsetAction_injective lo (show j < Fintype.card Λ by omega)
  obtain ⟨x,hx⟩ : ∃ x, q x ≠ x := by
    by_contra! eq
    have idq : q = 1 := Perm.ext eq
    have ids : swap a b = 1 := by
      apply faithful
      rw [map_one]
      apply Perm.ext
      intro s
      apply F.injective
      rw [hq,idq,map_one]
      rfl
    apply ne.symm
    simpa using DFunLike.congr_fun ids a
  obtain ⟨p,hp⟩ := h.backward (swap x (q x))
  have fix (s) (e : subsetAction Λ j (swap a b) s = s) :
      subsetAction Λ j p s = s := by
    apply F.injective
    rw [hp]
    apply swap_fixed
    have keep : subsetAction Λ j q (F s) = F s := (hq s).symm.trans (congrArg F e)
    have k : q x ∈ (subsetAction Λ j q (F s)).val ↔ x ∈ (F s).val :=
      tracks_subsetAction Λ j q (F s) x
    rw [keep] at k
    exact k.symm
  rcases support_minimal lo room a b p fix with idp|eq
  · have ids : swap x (q x) = 1 := by
      apply faithful
      rw [map_one]
      apply Perm.ext
      intro t
      obtain ⟨s,rfl⟩ := F.surjective t
      rw [← hp,idp,map_one]
      rfl
    exact (hx (by simpa using DFunLike.congr_fun ids x)).elim
  exact ⟨x,q x,hx.symm,eq ▸ hp⟩

end ThreePlane.Exchange.Letters.Johnson
