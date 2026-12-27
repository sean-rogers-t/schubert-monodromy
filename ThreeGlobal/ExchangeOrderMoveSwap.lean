module

public import ThreeGlobal.ExchangeOrderMoveSlice

/-!
# An oriented movement within a parent is a single transposition

Two disjoint letter swaps would make the same sign occur at both
ends of a moved child pair. For subset size at least two, use the
overlap of the two constant slices. For singletons, use a third child.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Ω I Λ Z : Type} [Group G]
    {π : G →* Perm Ω} {g : G} {j : ℕ} {i : I} {p : Perm Λ}
    {e : Ω ≃ I × Subsets Λ j} {s : Ω → Z}
    {a b c d : Λ}

private theorem singleton_conflict {e : Ω ≃ I × Subsets Λ 1}
    (o : Oriented π e g s) (m : At π (subsetAction Λ 1) e g i i p)
    (inv : Function.Involutive p) (ha : p a ≠ a) (hc : p c ≠ c)
    (ca : c ≠ a) (cb : c ≠ p a) : False := by
  let f (x : Λ) : Subsets Λ 1 := ⟨{x},card_singleton _⟩
  have adj {x y : Λ} (ne : x ≠ y) : Adj (f x).val (f y).val := by
    exact adj_of_small (fun h => ne (mem_singleton.mp (show x ∈ (f y).val by rw [← h]; exact mem_singleton_self x)))
      ((f x).prop.trans (f y).prop.symm) (f x).prop.le
  have diff {x y : Λ} (ne : p x ≠ y) :
      π g (e.symm (i,f x)) ≠ e.symm (i,f y) :=
    m.moves_slice (mem_singleton_self _) (fun h => ne (mem_singleton.mp h))
  have ac := o.adjacent i _ _ (adj ca.symm) (diff ha) (diff hc) (diff cb.symm)
  have bc := o.adjacent i _ _ (adj cb.symm) (diff (show p (p a) ≠ p a by rw [inv]; exact ha.symm))
    (diff hc) (diff (show p (p a) ≠ c by rw [inv]; exact ca.symm))
  have step : subsetAction Λ 1 p (f a) = f (p a) := by
    apply Subtype.ext
    exact map_singleton p.toEmbedding a
  exact o.flip _ (diff ha) (by rw [m.apply,step,bc,ac])

variable [Fintype Λ]

private theorem two_in_two_out (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (cb : c ≠ b) (cd : c ≠ d) :
    ∃ x : Subsets Λ j, a ∈ x.val ∧ b ∉ x.val ∧ c ∈ x.val ∧ d ∉ x.val := by
  classical
  let D : Finset Λ := {a,b,c,d}
  have bound : j-2 ≤ Dᶜ.card := by
    rw [card_compl]
    have one := card_insert_le a ({b,c,d} : Finset Λ)
    have two := card_insert_le b ({c,d} : Finset Λ)
    rw [card_pair cd] at two
    unfold D
    omega
  obtain ⟨t,st,ct⟩ := exists_subset_card_eq bound
  have out (x) (hx : x ∈ D) : x ∉ t := fun h => mem_compl.mp (st h) hx
  have at' := out a (by simp [D])
  have bt := out b (by simp [D])
  have ct' := out c (by simp [D])
  have dt := out d (by simp [D])
  have size : (insert a (insert c t)).card = j := by
    rw [card_insert_of_notMem (by simp [ac,at']),card_insert_of_notMem ct',ct]
    omega
  exact ⟨⟨_,size⟩,by simp,by simp [ab.symm,cb.symm,bt],by simp,by simp [ad.symm,cd.symm,dt]⟩

private theorem double_conflict (o : Oriented π e g s)
    (m : At π (subsetAction Λ j) e g i i p)
    (inv : Function.Involutive p) (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (ha : p a ≠ a) (hc : p c ≠ c) (ca : c ≠ a) (cb : c ≠ p a) : False := by
  have da : p c ≠ a := fun eq => cb ((inv c).symm.trans (congrArg p eq))
  have db : p c ≠ p a := p.injective.ne ca
  obtain ⟨x,ax,bx,cx,dx⟩ := two_in_two_out lo hi ha.symm ca.symm da.symm cb hc.symm
  obtain ⟨y,ay,by',dy,cy⟩ := two_in_two_out lo hi ha.symm da.symm ca.symm db hc
  have cp : c ∈ (subsetAction Λ j p y).val := by
    have k := ((tracks_subsetAction Λ j) p y (p c)).mpr dy
    change p (p c) ∈ (subsetAction Λ j p y).val at k
    rwa [inv] at k
  have dp : p c ∉ (subsetAction Λ j p y).val :=
    fun h => cy (((tracks_subsetAction Λ j) p y c).mp h)
  apply o.flip _ (m.moves_slice ay by')
  rw [m.apply,← o.slice m cx dx cp dp,o.slice m ax bx ay by']

theorem Oriented.letter_swap [DecidableEq Λ] (o : Oriented π e g s)
    (m : At π (subsetAction Λ j) e g i i p)
    (inv : Function.Involutive (π g)) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (ha : p a ≠ a) : p = swap a (p a) := by
  have iv := m.letters_involutive inv lo hi
  apply Perm.ext
  intro c
  by_cases ca : c = a
  · rw [ca,swap_apply_left]
  by_cases cb : c = p a
  · rw [cb,swap_apply_right,iv]
  rw [swap_apply_of_ne_of_ne ca cb]
  by_contra hc
  by_cases one : j = 1
  · subst j
    exact singleton_conflict o m iv ha hc ca cb
  exact double_conflict o m iv (by omega) hi ha hc ca cb

end ThreePlane.Exchange.Wreath
