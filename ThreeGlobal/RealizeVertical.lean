module

public import ThreeGlobal.RealizeDetect

/-!
# A one-fiber subgroup accounts for a quotient generated vertically

If the vertical subgroup maps onto a quotient, the kernel of the
quotient still acts transitively on indices. Thus a supported element
in any fiber has the same image as one in a chosen fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath

variable {G Q Ω I Y Λ A : Type} [Group G] [Group Q] [Group A]
  {π : G →* Perm Ω} {q : Q →* Perm I} {ρ : G →* Perm I}
  {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y} {p : G →* A}

theorem supported (stage : Exact π q α e ⊥) (i : I) (t : Perm Λ) :
    ∃ g, OnClass π α e ⊥ g i t := by
  obtain ⟨g,hg,off⟩ := stage.isolate i t
  refine ⟨g,fun j h x => ?_,fun j h x => ?_⟩
  · change i = j at h
    subst j
    rw [hg,e.apply_symm_apply]
  rw [off j h,e.apply_symm_apply,map_one,Perm.one_apply]

theorem supported_hom (stage : Exact π q α e ⊥) (kill : ∀ g, π g = 1 → p g = 1) (i : I) :
    ∃ w : Perm Λ →* A, ∀ g t, OnClass π α e ⊥ g i t → w t = p g := by
  choose f hf using supported stage i
  have agree {g k : G} {t} (u : OnClass π α e ⊥ g i t) (v : OnClass π α e ⊥ k i t) :
      p g = p k := by
    have same : π g = π k := by
      apply Perm.ext
      intro x
      obtain ⟨⟨j,y⟩,rfl⟩ := e.symm.surjective x
      by_cases h : (⊥ : Setoid I).r i j
      · rw [(u.1 j h).apply,(v.1 j h).apply]
      rw [(u.2 j h).apply,(v.2 j h).apply]
    have eq := kill (g*k⁻¹) (by rw [map_mul,map_inv,same,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at eq
  let w : Perm Λ →* A := {
    toFun t := p (f t)
    map_one' := (agree (hf 1) OnClass.one).trans (map_one p)
    map_mul' t s := (agree (hf _) ((hf t).mul (hf s))).trans (map_mul p _ _) }
  exact ⟨w,fun g t u => agree (hf t) u⟩

theorem kernel_moves (pr : ∀ g x, (e (π g x)).1 = ρ g (e x).1)
    (stage : Exact π q α e ⊥) (trans : ∀ i j, ∃ δ, q δ i = j) [Nonempty Y]
    (vertical : ρ.ker.map p = ⊤) (i j : I) : ∃ n, p n = 1 ∧ ρ n i = j := by
  obtain ⟨δ,hδ⟩ := trans i j
  obtain ⟨g,hg⟩ := stage.horizontal δ
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have mv := pr g (e.symm (i,y))
  rw [hg,e.apply_symm_apply,e.apply_symm_apply,hδ] at mv
  obtain ⟨k,hk,eq⟩ := Subgroup.mem_map.mp (show p g ∈ ρ.ker.map p from
    vertical.symm ▸ Subgroup.mem_top _)
  refine ⟨g*k⁻¹,by rw [map_mul,map_inv,eq,mul_inv_cancel],?_⟩
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp hk,inv_one,mul_one]
  exact mv.symm

theorem supported_image [Nonempty Y] (pr : ∀ g x, (e (π g x)).1 = ρ g (e x).1)
    (stage : Exact π q α e ⊥) (trans : ∀ i j, ∃ δ, q δ i = j)
    (vertical : ρ.ker.map p = ⊤) {i : I} {w : Perm Λ →* A}
    (hw : ∀ g t, OnClass π α e ⊥ g i t → w t = p g)
    {g j t} (u : OnClass π α e ⊥ g j t) : p g ∈ w.range := by
  obtain ⟨n,hn,mv⟩ := kernel_moves pr stage trans vertical j i
  obtain ⟨δ,σ,c,s⟩ := stage.forward n
  have r := u.conjugate (invariant_bot q) c s
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have eq := pr n (e.symm (j,y))
  rw [(s j).apply,e.apply_symm_apply,e.apply_symm_apply,mv] at eq
  change q δ j = i at eq
  rw [eq] at r
  exact ⟨_,(hw _ _ r).trans (by rw [map_mul,map_mul,map_inv,hn,one_mul,inv_one,mul_one])⟩

end ThreePlane.Exchange.Realize
