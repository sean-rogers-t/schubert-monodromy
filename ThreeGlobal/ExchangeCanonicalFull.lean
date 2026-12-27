module

public import ThreeGlobal.ExchangeCanonicalOrder
public import ThreeGlobal.ExchangeCanonicalLabel
public import ThreeGlobal.ExchangeNormalizer

/-!
# Canonical numbered orbits and the full symmetric-group normalizer
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {Γ X Y : Type} {h : H →* Perm J} {a : I ≃ J}
  {ys : List (ℕ × ℕ)} {v : J → J → ℕ}

variable {p : H →* Perm Ω} {f : Perm Ω}

theorem same_map (f : Perm Ω) :
    SameAction π p f ↔ π.range.map (MulAut.conj f).toMonoidHom = p.range := by
  have step (g : G) (k : H) :
      (MulAut.conj f).toMonoidHom (π g) = p k ↔ ∀ x, f (π g x) = p k (f x) := by
    change f * π g * f⁻¹ = p k ↔ _
    rw [mul_inv_eq_iff_eq_mul]
    exact ⟨fun eq x => DFunLike.congr_fun eq x,fun eq => Perm.ext fun x => eq x⟩
  constructor
  · intro h
    apply le_antisymm
    · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      obtain ⟨k,hk⟩ := h.forward g
      exact ⟨k,((step g k).mpr hk).symm⟩
    rintro _ ⟨k,rfl⟩
    obtain ⟨g,hg⟩ := h.backward k
    exact ⟨_,⟨g,rfl⟩,(step g k).mpr hg⟩
  intro eq
  constructor
  · intro g
    have m : (MulAut.conj f).toMonoidHom (π g) ∈ p.range :=
      eq.le ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := m
    exact ⟨k,(step g k).mp hk.symm⟩
  intro k
  obtain ⟨_,⟨g,rfl⟩,hk⟩ := eq.ge (show p k ∈ p.range from ⟨k,rfl⟩)
  exact ⟨g,(step g k).mp hk⟩

theorem Tower.normalizer (t : Tower π xs) :
    Subgroup.normalizer π.range = pairNormalizer π := by
  obtain ⟨z,a⟩ := t.numbering
  refine le_antisymm ?_ inf_le_right
  intro u hu
  refine ⟨(a.mem_pairClosure u).mpr ?_,hu⟩
  have same : SameAction π π u :=
    (same_map u).mpr (Subgroup.mem_normalizer_iff_map_conj_eq.mp hu)
  exact a.identify a same

theorem Tower.symmetric_index (t : Tower π xs) :
    π.range.relIndex (Subgroup.normalizer π.range) = 2 ^ mirrorLayers xs := by
  rw [t.normalizer,t.normalizer_index]

theorem Numbering.conjugates (a : Numbering π xs z) :
    pairConjugates π = {U : Subgroup (Perm Ω) | ∃ ys, Numbering U.subtype ys z} := by
  ext U
  have rangeU : U.subtype.range = U := Subgroup.range_subtype U
  constructor
  · rintro ⟨u,hu⟩
    have same : SameAction π U.subtype u.val := (same_map _).mpr (hu.trans rangeU.symm)
    refine ⟨xs,?_⟩
    have h := a.transfer same
    have eq : (fun x y => z (u.val.symm x) (u.val.symm y)) = z :=
      funext fun x => funext fun y =>
        (a.mem_pairClosure _).mp ((pairClosure π).inv_mem u.prop) x y
    rwa [eq] at h
  rintro ⟨ys,b⟩
  obtain ⟨u,same⟩ := a.tower.same_of_eq b.tower (a.identical b)
  exact ⟨⟨u,(a.mem_pairClosure _).mpr (a.identify b same)⟩,
    ((same_map _).mp same).trans rangeU⟩

end ThreePlane.Exchange.Wreath
