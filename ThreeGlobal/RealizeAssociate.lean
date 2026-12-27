module

public import ThreeGlobal.RealizeWrap

/-!
# Associativity and change of coordinates for exact wreath products
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {Q P H I Y Z : Type} [Group Q] [Group P] [Group H]
  {q : Q →* Perm I} {α : P →* Perm Y} {β : H →* Perm Z}

theorem wreath_assoc (q : Q →* Perm I) (α : P →* Perm Y) (β : H →* Perm Z) :
    SameAction (wreath (wreath q α) β) (wreath q (wreath α β)) (Equiv.prodAssoc _ _ _) := by
  constructor
  · intro s
    obtain ⟨a,p,hs⟩ := s.property
    obtain ⟨b,r,ha⟩ := a.property
    let t : I → wreathGroup α β := fun i =>
      ⟨coordinatePerm α β (r i) (fun y => p (i,y)),r i,(fun y => p (i,y)),fun _ _ => rfl⟩
    refine ⟨⟨coordinatePerm q (wreath α β) b t,b,t,fun _ _ => rfl⟩,?_⟩
    rintro ⟨⟨i,y⟩,z⟩
    change Equiv.prodAssoc _ _ _ (s.val ((i,y),z)) = _
    rw [hs (i,y)]
    change Equiv.prodAssoc _ _ _ (a.val (i,y),_) = _
    rw [ha i]
    rfl
  intro t
  obtain ⟨a,p,ht⟩ := t.property
  choose b r hp using fun i => (p i).property
  let s : wreathGroup q α := ⟨coordinatePerm q α a b,a,b,fun _ _ => rfl⟩
  let c : I × Y → H := fun u => r u.1 u.2
  refine ⟨⟨coordinatePerm (wreath q α) β s c,s,c,fun _ _ => rfl⟩,?_⟩
  rintro ⟨⟨i,y⟩,z⟩
  change _ = t.val (i,y,z)
  rw [ht i]
  change _ = (_, (p i).val (y,z))
  rw [hp i y]
  rfl

theorem wreath_left {e : I ≃ Y} (h : SameAction q α e) (β : H →* Perm Z) :
    SameAction (wreath q β) (wreath α β) (e.prodCongr (Equiv.refl Z)) := by
  constructor
  · intro s
    obtain ⟨a,p,hs⟩ := s.property
    obtain ⟨b,hb⟩ := h.forward a
    refine ⟨⟨coordinatePerm α β b (p ∘ e.symm),b,p ∘ e.symm,fun _ _ => rfl⟩,?_⟩
    rintro ⟨i,z⟩
    change (e.prodCongr (Equiv.refl Z)) (s.val (i,z)) =
      (α b (e i),β (p (e.symm (e i))) z)
    rw [hs i,e.symm_apply_apply]
    exact Prod.ext (hb i) rfl
  intro t
  obtain ⟨b,r,ht⟩ := t.property
  obtain ⟨a,ha⟩ := h.backward b
  refine ⟨⟨coordinatePerm q β a (r ∘ e),a,r ∘ e,fun _ _ => rfl⟩,?_⟩
  rintro ⟨i,z⟩
  change _ = t.val (e i,z)
  rw [ht (e i)]
  exact Prod.ext (ha i) rfl

theorem wreath_right {e : Y ≃ Z} (q : Q →* Perm I) (h : SameAction α β e) :
    SameAction (wreath q α) (wreath q β) ((Equiv.refl I).prodCongr e) := by
  constructor
  · intro s
    obtain ⟨a,p,hs⟩ := s.property
    choose r hr using fun i => h.forward (p i)
    refine ⟨⟨coordinatePerm q β a r,a,r,fun _ _ => rfl⟩,?_⟩
    rintro ⟨i,y⟩
    change ((Equiv.refl I).prodCongr e) (s.val (i,y)) = _
    rw [hs i]
    exact Prod.ext rfl (hr i y)
  intro t
  obtain ⟨a,r,ht⟩ := t.property
  choose p hp using fun i => h.backward (r i)
  refine ⟨⟨coordinatePerm q α a p,a,p,fun _ _ => rfl⟩,?_⟩
  rintro ⟨i,y⟩
  change _ = t.val (i,e y)
  rw [ht i]
  exact Prod.ext rfl (hp i y)

end ThreePlane.Exchange.Realize
