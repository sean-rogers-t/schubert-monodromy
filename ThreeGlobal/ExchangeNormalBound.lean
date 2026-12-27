module

public import ThreeGlobal.ExchangeNormalBoundQuotient
public import ThreeGlobal.ExchangeIntervalHalf

/-!
# The largest normal quotient visible from a point

Among subgroups containing the point stabilizer, normality is
equivalent to index at most two. A proper normal subgroup in this
interval exists precisely for an outermost two-letter layer, and
then it is unique.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Intervals

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {xs : List (ℕ × ℕ)}
    {x : Ω} {H J : Subgroup G}

theorem Tower.overgroups_chain (h : Tower π xs) (c : Intervals.point π x ≤ H)
    (d : Intervals.point π x ≤ J) : H ≤ J ∨ J ≤ H := by
  have tr := h.full.transitive
  have a := rel_inv tr c
  have b := rel_inv tr d
  have l := block_le tr a b x
  have r := block_le tr b a x
  rw [block_rel,block_rel] at l r
  exact (h.chain _ _ a b).imp l.mpr r.mpr

theorem Tower.overgroup_finite (h : Tower π xs) (c : Intervals.point π x ≤ H) :
    H.FiniteIndex := by
  have := h.full.nonempty
  have := h.full.finite
  have : (Intervals.point π x).FiniteIndex :=
    ⟨by rw [point_index h.full.transitive]; exact Nat.card_pos.ne'⟩
  exact Subgroup.finiteIndex_of_le c

theorem Tower.overgroup_unique (h : Tower π xs)
    (c : Intervals.point π x ≤ H) (d : Intervals.point π x ≤ J)
    (eq : H.index = J.index) : H = J := by
  have := h.overgroup_finite c
  have := h.overgroup_finite d
  rcases h.overgroups_chain c d with l|l
  · exact Subgroup.eq_of_index_dvd_index l eq.dvd
  exact (Subgroup.eq_of_index_dvd_index l eq.symm.dvd).symm

/-- A subgroup containing the point stabilizer is normal exactly when
the corresponding quotient has at most two points. -/
theorem Tower.normal_iff (h : Tower π xs) (c : Intervals.point π x ≤ H) :
    H.Normal ↔ H.index ≤ 2 := by
  refine ⟨h.normal_bound x H c,fun le => ?_⟩
  have := (h.overgroup_finite c).index_ne_zero
  rcases show H.index = 1 ∨ H.index = 2 by omega with a|a
  · rw [Subgroup.index_eq_one.mp a]
    infer_instance
  exact ⟨fun _ hg _ => by simp_rw [Subgroup.mul_mem_iff_of_index_two a,hg,iff_true,
    Subgroup.inv_mem_iff]⟩

theorem Tower.index_two_iff (h : Tower π xs) (x : Ω) :
    (∃ H : Subgroup G, Intervals.point π x ≤ H ∧ H.index = 2) ↔
      xs.getLast? = some (2,1) := by
  constructor
  · rintro ⟨H,c,e⟩
    exact ((h.normal_index x H c ((h.normal_iff c).mpr e.le)).resolve_left
      (by omega)).2
  intro b
  obtain ⟨v,hv,half⟩ := (half_iff h.parameters).mpr b
  obtain ⟨R,i,rfl⟩ := (h.sizes_iff x v).mp hv
  have := h.full.finite
  have : Nonempty {y // R.r x y} := ⟨⟨x,R.refl x⟩⟩
  have pos : 0 < classSize R x := Nat.card_pos
  exact ⟨_,point_le i x,Nat.eq_of_mul_eq_mul_left pos
    ((class_mul h.full.transitive i x).trans (h.degree.trans half.symm))⟩

theorem Tower.proper_normal_iff (h : Tower π xs) (x : Ω) :
    (∃! H : Subgroup G, Intervals.point π x ≤ H ∧ H.Normal ∧ H ≠ ⊤) ↔
      xs.getLast? = some (2,1) := by
  constructor
  · rintro ⟨H,⟨c,n,u⟩,_⟩
    exact ((h.normal_index x H c n).resolve_left (mt Subgroup.index_eq_one.mp u)).2
  intro b
  obtain ⟨H,c,e⟩ := (h.index_two_iff x).mpr b
  refine ⟨H,⟨c,(h.normal_iff c).mpr e.le,fun f => ?_⟩,?_⟩
  · have := Subgroup.index_eq_one.mpr f
    omega
  rintro J ⟨d,n,u⟩
  have eq := ((h.normal_index x J d n).resolve_left (mt Subgroup.index_eq_one.mp u)).1
  exact h.overgroup_unique d c (eq.trans e.symm)

/-- The maximal quotient killing one point stabilizer, equivalently
all point stabilizers, has this exact order. -/
theorem Tower.normalClosure_index (h : Tower π xs) (x : Ω) :
    (Subgroup.normalClosure (Intervals.point π x : Set G)).index =
      if xs.getLast? = some (2,1) then 2 else 1 := by
  let C := Subgroup.normalClosure (Intervals.point π x : Set G)
  have c : Intervals.point π x ≤ C := Subgroup.subset_normalClosure
  have alt := h.normal_index x C c inferInstance
  split
  · rename_i b
    obtain ⟨J,d,e⟩ := (h.index_two_iff x).mpr b
    have : J.Normal := (h.normal_iff d).mpr e.le
    have le : C ≤ J := Subgroup.normalClosure_le_normal d
    refine (alt.resolve_left ?_).1
    intro one
    have top : J = ⊤ := top_unique ((Subgroup.index_eq_one.mp one) ▸ le)
    have := Subgroup.index_eq_one.mpr top
    omega
  rename_i b
  exact alt.resolve_right fun t => b t.2

end ThreePlane.Exchange.Wreath
