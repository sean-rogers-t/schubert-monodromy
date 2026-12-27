module

public import ThreeGlobal.RealizeLetterCharacter
public import ThreeGlobal.ExchangeWreathInduced

/-!
# Detecting nontrivial quotient actions by quadratic characters

The acting group may have a kernel. Only quotients factoring through
its permutation image are tested.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {G Q Ω I Y A : Type} [Group G] [Group Q] [Group A]
  {π : G →* Perm Ω} {q : Q →* Perm I} {f : Ω → I} {ρ : G →* Perm I}

def Detect (π : G →* Perm Ω) : Prop :=
  ∀ (A : Type) [Group A] [Nontrivial A] (p : G →* A),
    Function.Surjective p → (∀ g, π g = 1 → p g = 1) → HasSign A

theorem same_of_projection (pr : Projects π q f) (onto : Function.Surjective f) :
    ∃ ρ : G →* Perm I, (∀ g x, f (π g x) = ρ g (f x)) ∧ SameAction q ρ (Equiv.refl I) := by
  obtain ⟨u,act⟩ := induced_action (π := π) onto (by
    intro g x y eq
    obtain ⟨k,hk⟩ := pr.forward g
    rw [hk,hk,eq])
  refine ⟨u,act,?_,?_⟩
  · intro k
    obtain ⟨g,hg⟩ := pr.backward k
    refine ⟨g,fun i => ?_⟩
    obtain ⟨x,rfl⟩ := onto i
    exact (hg x).symm.trans (act _ _)
  intro g
  obtain ⟨k,hk⟩ := pr.forward g
  refine ⟨k,fun i => ?_⟩
  obtain ⟨x,rfl⟩ := onto i
  exact (hk x).symm.trans (act _ _)

theorem Detect.same (test : Detect q) (same : SameAction q ρ (Equiv.refl I)) : Detect ρ := by
  intro A _ _ p onto kill
  have agree {g h} (eq : ρ g = ρ h) : p g = p h := by
    have u := kill (g*h⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at u
  choose t ht using same.forward
  have lift (k : Q) : ρ (t k) = q k := Perm.ext fun i => (ht k i).symm
  let v : Q →* A := {
    toFun k := p (t k)
    map_one' := kill _ (by rw [lift,map_one])
    map_mul' k l := by
      rw [← map_mul]
      apply agree
      rw [lift,map_mul,map_mul,lift,lift] }
  apply test A v
  · intro a
    obtain ⟨g,rfl⟩ := onto a
    obtain ⟨k,hk⟩ := same.backward g
    exact ⟨k,agree ((lift k).trans (Perm.ext hk))⟩
  intro k hk
  exact kill _ ((lift k).trans hk)

theorem Detect.of_proper_vertical (test : Detect ρ) [Nontrivial A] {p : G →* A}
    (onto : Function.Surjective p) (ne : ρ.ker.map p ≠ ⊤) : HasSign A := by
  have : (ρ.ker.map p).Normal := (inferInstance : ρ.ker.Normal).map p onto
  have : Nontrivial (A ⧸ ρ.ker.map p) := QuotientGroup.nontrivial_iff.mpr ne
  let v := QuotientGroup.mk' (ρ.ker.map p)
  have surj := QuotientGroup.mk'_surjective (ρ.ker.map p)
  have u := test _ (v.comp p) (surj.comp onto) (fun g hg =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map.mpr ⟨g,MonoidHom.mem_ker.mpr hg,rfl⟩))
  exact u.pull v surj

end ThreePlane.Exchange.Realize
