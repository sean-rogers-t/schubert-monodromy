module

public import ThreeGlobal.RealizeAssociate

/-!
# The exact imprimitive product of two full towers is full
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Letters

variable {Q P I Y : Type} [Group Q] [Group P] {q : Q →* Perm I} {α : P →* Perm Y}

theorem wreath_point (q : Q →* Perm I) (one : ∃ y : Y, ∀ x, x = y) :
    ∃ e, SameAction (wreath q α) q e := by
  obtain ⟨y,hy⟩ := one
  let e : I × Y ≃ I := ⟨Prod.fst,fun i => (i,y),
    fun u => Prod.ext rfl (hy u.2).symm,fun _ => rfl⟩
  refine ⟨e,?_,?_⟩
  · intro s
    obtain ⟨a,p,hs⟩ := s.property
    exact ⟨a,fun u => congrArg Prod.fst (hs u.1 u.2)⟩
  exact fun a => ⟨⟨coordinatePerm q α a 1,a,1,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem point_wreath (α : P →* Perm Y) (one : ∃ i : I, ∀ x, x = i) :
    ∃ e, SameAction (wreath q α) α e := by
  obtain ⟨i,hi⟩ := one
  let e : I × Y ≃ Y := ⟨Prod.snd,fun y => (i,y),
    fun u => Prod.ext (hi u.1).symm rfl,fun _ => rfl⟩
  refine ⟨e,?_,?_⟩
  · intro s
    obtain ⟨a,p,hs⟩ := s.property
    refine ⟨p i,?_⟩
    rintro ⟨j,y⟩
    rw [hi j]
    exact congrArg Prod.snd (hs i y)
  exact fun b => ⟨⟨coordinatePerm q α 1 (fun _ => b),1,fun _ => b,fun _ _ => rfl⟩,
    fun _ => rfl⟩

theorem full_wreath (base : Full q) (inner : Full α) : Full (wreath q α) := by
  induction inner with
  | @point _ _ _ a one =>
    obtain ⟨_,h⟩ := wreath_point (α := a) q one
    exact base.transfer h.symm
  | @layer G Ω H J Λ _ _ _ _ π h j B e prev lo hi inv allowed stage ih =>
    have image := wrap_iff.mpr (by rw [allowed rfl] at stage; exact stage :
      Exact π h (subsetAction Λ j) e ⊥)
    have : Finite (I × J) := ih.finite
    let := Fintype.ofFinite (I × J)
    have full := Full.layer ih lo hi (wrap_iff.mp (wreath_wrap _ (subsetAction Λ j)))
    exact full.transfer ((wreath_assoc q h _).trans (wreath_right q image.same.symm))

theorem full_subset {Λ : Type} [Fintype Λ] {j : ℕ}
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) : Full (subsetAction Λ j) := by
  let p := MonoidHom.id (Perm Unit)
  have one : ∃ i : Unit, ∀ x, x = i := ⟨(),fun _ => rfl⟩
  have h : Full p := .point one
  obtain ⟨e,eq⟩ := point_wreath (q := p) (subsetAction Λ j) one
  exact (Full.layer h lo hi (wrap_iff.mp (wreath_wrap _ _))).transfer eq

end ThreePlane.Exchange.Realize
