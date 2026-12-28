module

public import ThreeGlobal.ExchangePieriPencil

/-!
# Degree one in the two-plane problem

If a linear space meets every solution and each of its points
extends to a solution, then the pencil joining two such points
and finiteness force uniqueness. This applies to a maximal weight
and to a triple of nonrectangular conditions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Pieri

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality
open scoped Pointwise

variable {K E ι : Type} [Field K] [Field E] [Fintype ι] {m n : ℕ}
    {a : ι → Fin 2 → ℕ} {g : ι → Frame E (Fin n)}

/-- A nonzero vector exists in any space of positive dimension. -/
theorem witness {A : Space E n} (h : 0 < finrank E A) : ∃ x ∈ A, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (fun e => (ne_of_gt h) (Submodule.finrank_eq_zero.mpr e))

variable [CharZero K]

theorem covered (s : Shape a n m) (A : Space (Generic K ι n) n)
    (met : ∀ P : ↥(solutions (geometricCell K ι n) a m), Meets P.val A)
    (lift : ∀ x ∈ A, x ≠ 0 → ∃ P : ↥(solutions (geometricCell K ι n) a m), x ∈ P.val) :
    Subsingleton ↥(solutions (geometricCell K ι n) a m) := by
  let L := Generic K ι n
  let Ω := ↥(solutions (geometricCell K ι n) a m)
  have : Finite Ω := (geometric_cell_finite K s).1
  refine ⟨fun P Q => ?_⟩
  obtain ⟨x,hx,ax,nx⟩ := met P
  obtain ⟨y,hy,ay,ny⟩ := met Q
  have extend (t : L) : ∃ R : Ω, x + t • y ∈ R.val := by
    by_cases z : x + t • y = 0
    · exact ⟨P,z ▸ Submodule.zero_mem _⟩
    exact lift _ (A.add_mem ax (A.smul_mem _ ay)) z
  choose R hr using extend
  obtain ⟨u,v,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite R
  have su := hr u
  have sv := hr v
  rw [← e] at sv
  have sy : y ∈ (R u).val := by
    apply ((R u).val.smul_mem_iff (sub_ne_zero.mpr ne)).mp
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using (R u).val.sub_mem su sv
  have sx : x ∈ (R u).val := by
    simpa only [add_sub_cancel_right] using
      (R u).val.sub_mem su ((R u).val.smul_mem u sy)
  exact (common_point s hx sx nx).trans (common_point s sy hy ny)

/-- Equality in one polygon inequality forces existence and uniqueness. -/
theorem maximal (K : Type) [Field K] [CharZero K] (s : Shape a n m) {i : ι}
    (sat : weight a i = width m a) : genericDegree K n m a = 1 := by
  let g := geometricCell K ι n
  have lift := fun x hx hne => extends_point s g sat.ge (x := x) hx hne
  have d := common_dim s g
  have e := cut_dim s g i
  obtain ⟨x,hx,nx⟩ := witness (A := cut g a m i) (by omega)
  obtain ⟨P,_⟩ := lift x hx nx
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨covered s (cut g a m i) (fun Q => (solution_iff.mp Q.property).2.2 i) lift,⟨P⟩⟩

theorem containing_line {B : Space E n} (p : ∃ y ∈ B, y ≠ 0) {x : Fin n → E} (h : x ∈ B) :
    ∃ y ∈ B, y ≠ 0 ∧ x ∈ E ∙ y := by
  by_cases z : x = 0
  · obtain ⟨y,hy,ny⟩ := p
    exact ⟨y,hy,ny,z ▸ Submodule.zero_mem _⟩
  exact ⟨_,h,z,Submodule.mem_span_singleton_self _⟩

theorem triple_unique (s : Shape a n m) {i j t : ι}
    (h : ∀ u ∈ active a, u = i ∨ u = j ∨ u = t) :
    Subsingleton ↥(solutions (geometricCell K ι n) a m) := by
  let g := geometricCell K ι n
  let A := cut g a m
  let Ω := ↥(solutions g a m)
  by_cases exists_point : Nonempty Ω
  swap
  · exact ⟨fun P _ => False.elim (exists_point ⟨P⟩)⟩
  obtain ⟨P₀⟩ := exists_point
  have avail (u : ι) : ∃ y ∈ A u, y ≠ 0 := by
    obtain ⟨y,_,hy,ny⟩ := (solution_iff.mp P₀.property).2.2 u
    exact ⟨_,hy,ny⟩
  by_cases shared : Meets (A i) (A j)
  · obtain ⟨x,hx,hx',nx⟩ := shared
    have all (P : Ω) : x ∈ P.val := by
      by_contra hp
      obtain ⟨y,hy,hy',ny⟩ := (solution_iff.mp P.property).2.2 t
      have d : finrank (Generic K ι n) (join y x) = 2 :=
        join_dim ny (fun c => hp (span_le hy c))
      have sr : Solution g a m (join y x) := by
        refine solution_of_active s d (join_le hy'.1 hx.1) ?_
        intro u hu
        rcases h u hu with rfl | rfl | rfl
        · exact ⟨_,join_right _ _,hx,nx⟩
        · exact ⟨_,join_right _ _,hx',nx⟩
        exact ⟨_,join_left _ _,hy',ny⟩
      let R : Ω := ⟨_,sr⟩
      have e : R = P := common_point s (join_left _ _) hy ny
      exact hp (e ▸ (show x ∈ R.val from join_right _ _))
    exact ⟨fun P Q => common_point s (all P) (all Q) nx⟩
  have dis : Disjoint (A i) (A j) :=
    Submodule.disjoint_def.mpr (fun x xi xj => by_contra fun nx => shared ⟨x,xi,xj,nx⟩)
  apply covered s (A t ⊓ (A i ⊔ A j))
  · intro P
    have meet := (solution_iff.mp P.property).2.2
    obtain ⟨x,hx,xi,nx⟩ := meet i
    obtain ⟨y,hy,yj,ny⟩ := meet j
    obtain ⟨z,hz,zt,nz⟩ := meet t
    have d : finrank (Generic K ι n) (join x y) = 2 :=
      join_dim nx (fun c => ny (Submodule.disjoint_def.mp dis _ (span_le xi c) yj))
    have eq := Submodule.eq_of_le_of_finrank_eq (join_le hx hy) (d.trans P.property.1.symm)
    have le : P.val ≤ A i ⊔ A j := eq.symm.le.trans
      (join_le (Submodule.mem_sup_left xi) (Submodule.mem_sup_right yj))
    exact ⟨_,hz,⟨zt,le hz⟩,nz⟩
  intro z hz nz
  obtain ⟨x,xi,y,yj,e⟩ := Submodule.mem_sup.mp hz.2
  obtain ⟨p,pi,np,xp⟩ := containing_line (avail i) xi
  obtain ⟨q,qj,nq,yq⟩ := containing_line (avail j) yj
  have d : finrank (Generic K ι n) (join p q) = 2 :=
    join_dim np (fun c => nq (Submodule.disjoint_def.mp dis _ (span_le pi c) qj))
  have zmem : z ∈ join p q := Submodule.mem_sup.mpr ⟨_,xp,_,yq,e⟩
  suffices sol : Solution g a m (join p q) from ⟨⟨_,sol⟩,zmem⟩
  refine solution_of_active s d (join_le pi.1 qj.1) ?_
  intro u hu
  rcases h u hu with rfl | rfl | rfl
  · exact ⟨_,join_left _ _,pi,np⟩
  · exact ⟨_,join_right _ _,qj,nq⟩
  exact ⟨_,zmem,hz.1,nz⟩

/-- Rectangular conditions can be arbitrarily numerous. Only
the labels of positive residual weight count towards this bound. -/
theorem few_unique (s : Shape a n m) (h : (active a).card ≤ 3) :
    Subsingleton ↥(solutions (geometricCell K ι n) a m) := by
  classical
  rcases isEmpty_or_nonempty ι with he | hi
  · have ar := s.area
    simp at ar
    have e (P : ↥(solutions (geometricCell K ι n) a m)) : P.val = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [P.property.1,finrank_pi,Fintype.card_fin,s.size,ar,add_zero]
    exact ⟨fun P Q => Subtype.ext ((e P).trans (e Q).symm)⟩
  let i := Classical.choice hi
  rcases (show (active a).card = 0 ∨ (active a).card = 1 ∨ (active a).card = 2 ∨
      (active a).card = 3 by omega) with h0 | h1 | h2 | h3
  · apply triple_unique (i := i) (j := i) (t := i) s
    simp [Finset.card_eq_zero.mp h0]
  · obtain ⟨x,e⟩ := Finset.card_eq_one.mp h1
    apply triple_unique (i := x) (j := x) (t := x) s
    simp [e]
  · obtain ⟨x,y,_,e⟩ := Finset.card_eq_two.mp h2
    apply triple_unique (i := x) (j := y) (t := y) s
    simp [e]
  obtain ⟨x,y,z,_,_,_,e⟩ := Finset.card_eq_three.mp h3
  apply triple_unique (i := x) (j := y) (t := z) s
  simp [e]

end ThreePlane.Compute.Pieri
