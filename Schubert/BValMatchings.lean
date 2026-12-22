module

public import Schubert.BValJump
public import Schubert.BAltMatching

@[expose] public section

/-!
# Connectivity of the matching graph and the lower branch bound

The compact images of all lifted squares form a finite closed cover.
Two colors which agree on every matching give a consistent coloring
of that cover over the ordinary locus. Preconnectedness forces all
colors to agree. The linear bound for a closed sequence of matchings
therefore applies.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric

variable {X Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ}
    {p : Y → X} {D : Set X} {T : Finset ℝ}
    {F : Bool → ℝ × ℝ → X} {A : Bool → Fin d → ℝ × ℝ → Y}

namespace Labels

variable (B : Hemispheres D T F) (L : Labels p D F A)
    (C : Arcs T) (m : Fin (T.card+1) → Equiv.Perm (Fin d))
    (matchArc : ∀ j t, t ∈ C.arc j → Agree A (m j) t)
    (a b : Fin d → ℂ) (agree : ∀ j i, a i = b (m j i))

private def tag (a b : Fin d → ℂ) (i : Bool × Fin d) : ℂ :=
  if i.1 then a i.2 else b i.2

include B L matchArc agree in
omit [T2Space Y] in
private theorem on_seam (i j : Bool × Fin d) {t : ℝ} (ht : t ∈ segment)
    (reg : F i.1 (t,-1) ∉ D) (eq : A i.1 i.2 (t,-1) = A j.1 j.2 (t,-1)) :
    tag a b i = tag a b j := by
  have hf : F false (t,-1) ∉ D := by
    cases h : i.1
    · rwa [h] at reg
    · rw [h,B.seam _ ht] at reg
      exact reg
  have inj := L.inj false _ (edge_mem ht) hf
  obtain ⟨k,hk⟩ := C.cover t ht
  have e := matchArc k t hk
  have transfer (i j) (he : A true i (t,-1) = A false j (t,-1)) : a i = b j :=
    (agree k i).trans (congrArg b (inj ((e i).symm.trans he)))
  rcases i with ⟨_|_,i⟩ <;> rcases j with ⟨_|_,j⟩
  · exact congrArg b (inj eq)
  · exact (transfer _ _ eq.symm).symm
  · exact transfer _ _ eq
  · exact congrArg a (L.inj true _ (edge_mem ht) reg eq)

include B L matchArc agree in
private theorem overlap (i j : Bool × Fin d) {x y : ℝ × ℝ}
    (hx : x ∈ square) (hy : y ∈ square)
    (reg : F i.1 x ∉ D) (eq : A i.1 i.2 x = A j.1 j.2 y) :
    tag a b i = tag a b j := by
  have same : F i.1 x = F j.1 y :=
    (L.over _ _ _ hx).symm.trans ((congrArg p eq).trans (L.over _ _ _ hy))
  rcases B.same _ _ _ _ hx hy same with ⟨bb,rfl⟩ | ⟨rfl,side⟩ | ⟨side₁,side₂⟩
  · rw [← bb] at eq
    exact congrArg (tag a b) (Prod.ext bb (L.inj _ _ hx reg eq))
  · have ex : x = (x.1,-1) := Prod.ext rfl side
    exact L.on_seam B C m matchArc a b agree i j ((mem_square x).mp hx).1
      (by rwa [← ex]) (by rwa [← ex])
  · exact L.on_seam B C m matchArc a b agree i j left_end
      (by rw [B.collapse i.1 _ (edge_mem left_end) (.inl rfl)]
          exact B.infinity_regular)
      ((L.collapsed B _ i.2 ⟨hx,side₁⟩).symm.trans (eq.trans (L.collapsed B _ j.2 ⟨hy,side₂⟩)))

include B L matchArc agree in
theorem connected (conn : IsPreconnected (p ⁻¹' Dᶜ)) : ∀ x y, a x = a y := by
  let U (i : Bool × Fin d) := A i.1 i.2 '' square
  have closed (i) : IsClosed (U i) :=
    ((isCompact_closedBall (0 : ℝ × ℝ) 1).image_of_continuousOn (L.ca i.1 i.2)).isClosed
  have cover (z) (_ : z ∈ p ⁻¹' Dᶜ) : ∃ i, z ∈ U i := by
    obtain ⟨b,x,hx,e⟩ := B.cover (p z)
    obtain ⟨k,hk⟩ := L.all b x hx z e.symm
    exact ⟨(b,k),x,hx,hk⟩
  have compat (i j z) (reg : z ∈ p ⁻¹' Dᶜ) (hi : z ∈ U i) (hj : z ∈ U j) :
      tag a b i = tag a b j := by
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,e⟩ := hj
    exact L.overlap B C m matchArc a b agree i j hx hy
      (by rw [← L.over _ i.2 _ hx]; exact reg) e.symm
  have active (i) : ((p ⁻¹' Dᶜ) ∩ U (true,i)).Nonempty := by
    refine ⟨A true i (-1,-1),?_,(-1,-1),edge_mem left_end,rfl⟩
    change p (A true i (-1,-1)) ∉ D
    rw [L.over _ _ _ (edge_mem left_end)]
    exact B.infinity_regular
  exact fun x y => tags_constant conn U (tag a b) closed cover compat
    (true,x) (true,y) (active x) (active y)

end Labels

theorem matchings (B : Hemispheres D T F) (L : Labels p D F A)
    (conn : IsPreconnected (p ⁻¹' Dᶜ))
    (size : ∀ b ∈ D, Nat.card (p ⁻¹' {b}) + 1 = d) :
    ∃ m : Fin (T.card+1) → Equiv.Perm (Fin d),
      m (Fin.last T.card) = m 0 ∧
      (∀ j : Fin T.card, ∃ u v : Fin d, ∀ i, i ≠ u → i ≠ v → m j.succ i = m j.castSucc i) ∧
      (∀ a b : Fin d → ℂ, (∀ j i, a i = b (m j i)) → ∀ x y, a x = a y) := by
  obtain ⟨C⟩ := Arcs.exists_of_inside B.inside
  choose m hm using L.on_arc B C
  exact ⟨m,L.cycle B C m hm,L.small B size C m hm,fun a b h => L.connected B C m hm a b h conn⟩

theorem lower_bound (B : Hemispheres D T F) (L : Labels p D F A)
    (conn : IsPreconnected (p ⁻¹' Dᶜ))
    (size : ∀ b ∈ D, Nat.card (p ⁻¹' {b}) + 1 = d) :
    2*d ≤ D.ncard + 2 := by
  obtain ⟨m,hc,hs,ht⟩ := matchings B L conn size
  have le := BAlt.matching_bound m hc hs ht
  rwa [Fintype.card_fin,← two_mul,B.size] at le

end Schubert.BVal

