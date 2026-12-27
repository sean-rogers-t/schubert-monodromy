module

public import ThreeGlobal.RealizeVertical

/-!
# Every nontrivial quotient of a full wreath tower has a sign character

The claim concerns the actual permutation image. No faithfulness
assumption on the presenting group is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Wreath Letters

variable {G Q Ω I Y Λ A : Type} [Group G] [Group Q] [Group A]
  {π : G →* Perm Ω} {q : Q →* Perm I} {ρ : G →* Perm I}
  {α : Perm Λ →* Perm Y} {e : Ω ≃ I × Y} {p : G →* A}

private theorem belongs_to_image {w : Perm Λ →* A} (stage : Exact π q α e ⊥)
    (kill : ∀ g, π g = 1 → p g = 1)
    (supp : ∀ g j t, OnClass π α e ⊥ g j t → p g ∈ w.range)
    (s : Finset I) (g : G) (σ : I → Perm Λ) (hg : ∀ j, At π α e g j j (σ j))
    (off : ∀ j ∉ s, σ j = 1) : p g ∈ w.range := by
  classical
  induction s using Finset.induction_on generalizing g σ with
  | empty =>
    have eq : π g = 1 := by
      apply Perm.ext
      intro x
      obtain ⟨⟨j,y⟩,rfl⟩ := e.symm.surjective x
      rw [(hg j).apply,off j (Finset.notMem_empty _),map_one,Perm.one_apply,Perm.one_apply]
    rw [kill g eq]
    exact w.range.one_mem
  | @insert i s _ ih =>
    obtain ⟨h,hh⟩ := supported stage i (σ i)
    let τ (j : I) := if i = j then (1 : Perm Λ) else σ j
    have acts (j : I) : At π α e (h⁻¹*g) j j (τ j) := by
      by_cases ij : i = j
      · subst j
        simpa only [τ,ite_eq_left rfl,inv_mul_cancel] using
          (hh.1 i rfl).inv.mul (hg i)
      simpa only [τ,ite_eq_right ij,inv_one,one_mul] using
        (hh.2 j ij).inv.mul (hg j)
    have outside (j : I) (hj : j ∉ s) : τ j = 1 := by
      by_cases ij : i = j
      · exact ite_eq_left ij
      exact (ite_eq_right ij).trans (off _ (by simp [hj,Ne.symm ij]))
    simpa only [← map_mul,mul_inv_cancel_left] using w.range.mul_mem
      (supp _ _ _ hh) (ih _ _ acts outside)

theorem vertical_quotient [Nonempty Y] [Nonempty I] [Fintype I]
    (pr : ∀ g x, (e (π g x)).1 = ρ g (e x).1)
    (stage : Exact π q α e ⊥) (trans : ∀ i j, ∃ δ, q δ i = j)
    (vertical : ρ.ker.map p = ⊤) (kill : ∀ g, π g = 1 → p g = 1) :
    ∃ w : Perm Λ →* A, Function.Surjective w := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨w,hw⟩ := supported_hom stage kill i
  refine ⟨w,fun a => ?_⟩
  obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp (show a ∈ ρ.ker.map p from
    vertical.symm ▸ Subgroup.mem_top _)
  obtain ⟨δ,σ,_,s⟩ := stage.forward g
  have same (j : I) : q δ j = j := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    have eq := pr g (e.symm (j,y))
    rw [(s j).apply,e.apply_symm_apply,e.apply_symm_apply,MonoidHom.mem_ker.mp hg,Perm.one_apply] at eq
    exact eq
  exact belongs_to_image stage kill (fun _ _ _ => supported_image pr stage trans vertical hw)
    Finset.univ g σ (fun j => by simpa only [same] using s j)
    (fun j hj => (hj (Finset.mem_univ _)).elim)

theorem detect_of_full (tower : Full π) : Detect π := by
  induction tower with
  | point one =>
    intro A _ _ p onto kill
    obtain ⟨x,hx⟩ := one
    obtain ⟨a,ne⟩ := exists_ne (1 : A)
    obtain ⟨g,rfl⟩ := onto a
    exact (ne (kill g (Perm.ext fun u => (hx _).trans (hx _).symm))).elim
  | @layer _ _ _ _ _ _ _ _ _ _ _ _ _ e prev lo hi _ allowed stage ih =>
    have := prev.nonempty
    have := subset_nontrivial lo hi
    rw [allowed rfl] at stage
    intro A _ _ p onto kill
    obtain ⟨ρ,pr,same⟩ := same_of_projection stage.transport.projects (first_surjective e)
    by_cases all : ρ.ker.map p = ⊤
    · obtain ⟨w,hw⟩ := vertical_quotient pr stage prev.transitive all kill
      exact sign_of_permutation_quotient hw
    exact (ih.same same).of_proper_vertical onto all

end ThreePlane.Exchange.Realize
