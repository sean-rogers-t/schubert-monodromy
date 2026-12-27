module

public import ThreeGlobal.RealizeQuotient

/-!
# A joint independence criterion for copies of a full tower

For a subdirect product it suffices to exclude relations of quadratic
characters on the entire product. This is a joint criterion, in contrast
to tests of two coordinates at a time.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {G P Ω I : Type} [Group G] [Group P] {α : P →* Perm Ω}
  {f : I → G →* P}

def tuple (f : I → G →* P) : G →* (I → P) where
  toFun g i := f i g
  map_one' := funext fun i => map_one (f i)
  map_mul' g h := funext fun i => map_mul (f i) g h

def NoRelation (f : I → G →* P) : Prop :=
  ∀ χ : (I → P) →* ℤˣ, (∀ g, χ (tuple f g) = 1) → ∀ v, χ v = 1

theorem NoRelation.isolated (free : NoRelation f) (test : Detect α) (faith : Function.Injective α)
    (i : I) (onto : Function.Surjective (f i)) (s : Finset I) (is : i ∉ s)
    (surj : ∀ t : I → P, ∃ g, ∀ j ∈ s, f j g = t j) (p : P) :
    ∃ g, f i g = p ∧ ∀ j ∈ s, f j g = 1 := by
  classical
  let r : (I → P) →* (s → P) := {
    toFun v j := v j.val
    map_one' := rfl
    map_mul' _ _ := rfl }
  let u := r.comp (tuple f)
  have onto_u : Function.Surjective u := by
    intro z
    let t (j : I) := if hj : j ∈ s then z ⟨j,hj⟩ else 1
    obtain ⟨g,hg⟩ := surj t
    exact ⟨g,funext fun j => (hg j.val j.property).trans (dite_eq_left j.property)⟩
  let N := u.ker.map (f i)
  have nN : N.Normal := (inferInstance : u.ker.Normal).map (f i) onto
  by_cases top : N = ⊤
  · obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp (show p ∈ N from top.symm ▸ Subgroup.mem_top _)
    exact ⟨g,rfl,fun j hj => congrFun (MonoidHom.mem_ker.mp hg) ⟨j,hj⟩⟩
  have : Nontrivial (P ⧸ N) := QuotientGroup.nontrivial_iff.mpr top
  have kill (x : P) (h : α x = 1) : QuotientGroup.mk' N x = 1 := by
    rw [faith (h.trans (map_one α).symm),map_one]
  obtain ⟨χ,a,ha⟩ := test _ _ (QuotientGroup.mk'_surjective N) kill
  let t := χ.comp (QuotientGroup.mk' N)
  have kills (g : G) (hg : u g = 1) : (t.comp (f i)) g = 1 := by
    have ni : f i g ∈ N := Subgroup.mem_map.mpr ⟨g,MonoidHom.mem_ker.mpr hg,rfl⟩
    change χ (QuotientGroup.mk' N (f i g)) = 1
    rw [QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr ni,map_one]
  obtain ⟨ψ,hψ⟩ := descend_hom u onto_u (t.comp (f i)) kills
  let eval : (I → P) →* P := { toFun v := v i, map_one' := rfl, map_mul' _ _ := rfl }
  let rel := t.comp eval / ψ.comp r
  have trivial (g : G) : rel (tuple f g) = 1 := by
    change (t.comp (f i)) g / ψ (u g) = 1
    rw [hψ,div_self']
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  let z (j : I) := if j = i then x else 1
  have rz : r z = 1 := funext fun j => ite_eq_right (fun h : j.val = i => is (h ▸ j.property))
  have bad := free rel trivial z
  change t (z i) / ψ (r z) = 1 at bad
  rw [show z i = x from ite_eq_left rfl,rz,map_one,div_one] at bad
  exact (ha bad).elim

theorem NoRelation.surjective [Finite I] (free : NoRelation f)
    (test : Detect α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i)) : Function.Surjective (tuple f) := by
  classical
  have fill (s : Finset I) (t : I → P) : ∃ g, ∀ j ∈ s, f j g = t j := by
    induction s using Finset.induction_on generalizing t with
    | empty => exact ⟨1,fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s is ih =>
      obtain ⟨g,hg⟩ := ih t
      obtain ⟨k,hk,h⟩ := free.isolated test faith i (onto i) s is ih (t i * (f i g)⁻¹)
      refine ⟨k*g,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hs
      · rw [map_mul,hk,inv_mul_cancel_right]
      rw [map_mul,h _ hs,one_mul,hg _ hs]
  let := Fintype.ofFinite I
  intro t
  obtain ⟨g,hg⟩ := fill Finset.univ t
  exact ⟨g,funext fun i => hg _ (Finset.mem_univ _)⟩

theorem independent_iff [Finite I] (full : Full α) (faith : Function.Injective α)
    (onto : ∀ i, Function.Surjective (f i)) : Function.Surjective (tuple f) ↔ NoRelation f := by
  refine ⟨fun all χ h t => ?_,fun free => free.surjective (detect_of_full full) faith onto⟩
  obtain ⟨g,rfl⟩ := all t
  exact h g

end ThreePlane.Exchange.Realize
