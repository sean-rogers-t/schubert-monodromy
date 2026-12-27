module

public import ThreeGlobal.ExchangeWreathOrbital

/-!
# Synchronized wreath action on a family of complete components

The hypotheses use a map to the component set, arbitrary fiber charts,
invariant distances, transitivity on pairs in a common component, and
one nontrivial signed involution fixing the components as a set of indices.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G Q I Ω Λ D : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {f : Ω → I} {d : Ω → Ω → D} {g : G}
  {c : ∀ i, {x // f x = i} ≃ Λ} {i j : I} {σ : I → Perm Λ}
  [LinearOrder D] [Fintype Λ]

theorem Signed.coherent (s : Signed π f d g) (vg : Vertical π (coordinates f c) g σ) :
    Coherent (matrix c d) σ := by
  intro two
  have : Nonempty Λ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ends,lt⟩ := s.signs
  have choose_sign (i : I) : ∃ a, σ i ≠ 1 → point c i a ∈ S := by
    by_cases eq : σ i = 1
    · exact ⟨Classical.arbitrary _,fun ne => (ne eq).elim⟩
    have move : ¬∀ x, σ i x = x := fun h => eq (Perm.ext h)
    obtain ⟨x,hx⟩ := not_forall.mp move
    have moved : π g (point c i x) ≠ point c i x := by
      rw [(vg i).point_eq]
      exact (point_inj c i).ne hx
    rcases ends _ moved with h|h
    · exact ⟨_,fun _ => h⟩
    rw [(vg i).point_eq] at h
    exact ⟨_,fun _ => h⟩
  choose a ha using choose_sign
  refine ⟨a,fun i j hi hj => ?_⟩
  have v := lt _ (ha i hi) _ (ha j hj)
  rw [(vg i).point_eq] at v
  exact ⟨fun eq => v.ne (by rw [eq]),v⟩

variable [DecidableEq Λ]

theorem Signed.pattern (s : Signed π f d g) (dist : PreservesDistance π d)
    (orb : Orbital π f) (vg : Vertical π (coordinates f c) g σ)
    {a b : Λ} (ab : a ≠ b) (eq : π g (point c i a) = point c i b) :
    Pattern (matrix c d) i a b σ := by
  refine ⟨s.swap_at dist orb vg ab eq,s.simple dist orb vg,?_,s.coherent vg⟩
  have moved : π g (point c i a) ≠ point c i a := by
    rw [eq]
    exact (point_inj c i).ne ab.symm
  intro j x
  have v := s.bisector dist moved (point c j x)
  rw [(vg j).point_eq,(point_inj c j).eq_iff,eq] at v
  exact v

theorem Signed.swaps (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {x : Ω} (hx : π g x ≠ x)
    (c : ∀ i, {x // f x = i} ≃ Λ) : Swaps π (coordinates f c) (matrix c d) := by
  refine ⟨fun _ _ _ hg => dist.matrix hg,fun i a b ab => ?_⟩
  obtain ⟨k,u,eq⟩ := s.move dist pr orb hx
    ((point_in c i a).trans (point_in c i b).symm) ((point_inj c i).ne ab)
  obtain ⟨σ,v⟩ := u.vertical_action c
  exact ⟨k,σ,v,u.pattern dist orb v ab eq⟩

/-- Characterization of synchronization in the original points of two fibers. -/
def Linked (f : Ω → I) (d : Ω → Ω → D) (i j : I) : Prop :=
  ∃ a b u, f a = i ∧ f b = i ∧ f u = j ∧ d a u ≠ d b u

omit [LinearOrder D] [Fintype Λ] [DecidableEq Λ] in
theorem varies_iff_linked (c : ∀ i, {x // f x = i} ≃ Λ) :
    Varies (matrix c d i j) ↔ Linked f d i j := by
  constructor
  · rintro ⟨a,b,u,ne⟩
    exact ⟨_,_,_,point_in c i a,point_in c i b,point_in c j u,ne⟩
  rintro ⟨a,b,u,ha,hb,hu,ne⟩
  exact ⟨c i ⟨a,ha⟩,c i ⟨b,hb⟩,c j ⟨u,hu⟩,by
    simpa only [matrix,point,coordinates_symm,Equiv.symm_apply_apply] using ne⟩

variable [Nontrivial Λ]

/-- The invariant relation is intrinsic. The final coordinates differ
from the initial ones by a letter permutation in each fiber. -/
theorem Signed.exact [Finite I] (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {x : Ω} (hx : π g x ≠ x)
    (c : ∀ i, {x // f x = i} ≃ Λ) :
    ∃ B : Setoid I, ∃ t : I → Perm Λ, Invariant q B ∧
      (∀ i j, B.r i j ↔ Linked f d i j) ∧
      Exact π q (natural Λ) (rechart (coordinates f c) t) B := by
  have u := s.swaps dist pr orb hx c
  have tr := pr.transport (natural_by_letters π c)
  exact ⟨u.classes,u.chart,u.classes_invariant tr,fun _ _ => varies_iff_linked c,u.exact tr⟩

theorem Signed.recursive [Fintype I] (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {x : Ω} (hx : π g x ≠ x)
    (c : ∀ i, {x // f x = i} ≃ Λ) (prev : Recursive q) : Recursive π :=
  (s.swaps dist pr orb hx c).recursive (pr.transport (natural_by_letters π c)) prev

theorem Signed.full [Fintype I] (s : Signed π f d g) (dist : PreservesDistance π d)
    (pr : Projects π q f) (orb : Orbital π f) {x : Ω} (hx : π g x ≠ x)
    (c : ∀ i, {x // f x = i} ≃ Λ) (prev : Full q)
    (sep : ∀ i j, i ≠ j → ¬Linked f d i j) : Full π :=
  (s.swaps dist pr orb hx c).full (pr.transport (natural_by_letters π c)) prev
    (fun i j ne h => sep i j ne ((varies_iff_linked c).mp h))

end ThreePlane.Exchange.Wreath

