module

public import Schubert.FoldExistence
public import Schubert.SheetsResidue

@[expose] public section

/-! # A branch point forces more than one generic sheet

A uniformizer of the source prime cannot be a quotient of input
polynomials. Otherwise choose a denominator minimal for strict
divisibility. Its numerator is divisible by the branch equation,
forcing the denominator to have the same factor by order two.
-/

noncomputable section
namespace Schubert.Sheets
open MvPolynomial FrameMap Augmented

theorem not_a_fraction {R A : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    [CommRing A] [IsDomain A] (φ : R →+* A) (b : R) (f : A)
    (hb : ¬ IsUnit b) (hf : f ≠ 0) (div : ∀ r, f ∣ φ r ↔ b ∣ r)
    (ram : f ^ 2 ∣ φ b) : ¬ ∃ p q, φ q ≠ 0 ∧ f * φ q = φ p := by
  rintro ⟨p,q,nz,h⟩
  let T : Set R := {d | φ d ≠ 0 ∧ ∃ c, f * φ d = φ c}
  obtain ⟨d,⟨nd,c,eq⟩,minimal⟩ := wellFounded_dvdNotUnit.has_min T ⟨q,nz,p,h⟩
  obtain ⟨r,rfl⟩ := (div c).mp ⟨_,eq.symm⟩
  rw [map_mul] at eq
  have h₂ : f ^ 2 ∣ f * φ d := eq.symm ▸ dvd_mul_of_dvd_left ram _
  rw [sq,mul_dvd_mul_iff_left hf] at h₂
  obtain ⟨w,rfl⟩ := (div d).mp h₂
  rw [map_mul] at nd eq
  have nw := right_ne_zero_of_mul nd
  have ne : w ≠ 0 := fun e => nw (by rw [e,map_zero])
  have er : f * φ w = φ r := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nd)
    rwa [mul_left_comm]
  exact minimal w ⟨nw,r,er⟩ ⟨ne,b,hb,mul_comm _ _⟩

variable {k K F S α β ι : Type*} [Field k] [Field K] [Field F] [Field S]
    [Algebra k F] [Algebra k S] [Algebra F S] [IsScalarTower k F S]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {y : Target F α β (fun i => Fintype.card β - a i)} {w : SFrame S α β a}

theorem Cover.range_values (C : Cover k y w) (h : Module.finrank F S = 1) :
    IntermediateField.adjoin k (Set.range (values w)) = ⊤ := by
  let L := IntermediateField.adjoin k (Set.range (values w))
  have eq (j : TgtIdx α β a) : algebraMap F S (tEquiv (a:=a) y j) = values w j := by
    rw [values,C.projection]
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
  apply top_unique
  intro t _
  obtain ⟨s,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 t
  have hs : s ∈ IntermediateField.adjoin k (Set.range (tEquiv (a := a) y)) := by
    rw [C.full]; trivial
  refine IntermediateField.adjoin_induction k
    (motive := fun s _ => algebraMap F S s ∈ L) ?_ ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨j,rfl⟩
    rw [eq]
    exact IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
  · intro c
    rw [← IsScalarTower.algebraMap_apply]
    exact L.algebraMap_mem c
  · intro u v _ _ hu hv
    rw [map_add]; exact L.add_mem hu hv
  · intro u _ hu
    rw [map_inv₀]; exact L.inv_mem hu
  · intro u v _ _ hu hv
    rw [map_mul]; exact L.mul_mem hu hv

theorem Cover.ratio (C : Cover k y w) (h : Module.finrank F S = 1)
    (f : MvPolynomial (SrcIdx α β a) k) :
    let φ := (aeval (polynomials k α β a) : MvPolynomial (TgtIdx α β a) k →ₐ[k]
      MvPolynomial (SrcIdx α β a) k).toRingHom
    ∃ p q, φ q ≠ 0 ∧ f * φ q = φ p := by
  let φ := (aeval (polynomials k α β a) : MvPolynomial (TgtIdx α β a) k →ₐ[k]
      MvPolynomial (SrcIdx α β a) k).toRingHom
  let E := (aeval (entries w) : MvPolynomial (SrcIdx α β a) k →ₐ[k] S)
  have mem : E f ∈ IntermediateField.adjoin k (Set.range (values w)) := by
    rw [C.range_values h]; trivial
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_range_iff k _ _).mp mem
  have he (u) : E (φ u) = aeval (values w) u := eval_pullback w u
  by_cases hq : aeval (values w) q = 0
  · rw [hq,div_zero] at eq
    have hf := algebraicIndependent_iff.mp C.basis f eq
    exact ⟨0,1,by simp,by simp [hf]⟩
  refine ⟨p,q,fun e => hq ((he q).symm.trans (by rw [e,map_zero])),?_⟩
  apply algebraicIndependent_iff_injective_aeval.mp C.basis
  change E (f * φ q) = E (φ p)
  rw [map_mul,he,he]
  exact (eq_div_iff hq).mp eq

theorem Cover.nontrivial [Algebra k K] [CharZero K]
    [DecidableEq β] [DecidableEq ι] {e : (ι × β) ≃ Out α β ι a}
    {z : SFrame K α β a} (C : Cover k y w) (s : Survives k e z) :
    Module.finrank F S ≠ 1 := by
  classical
  obtain ⟨f,b,hf,hb,⟨-,-⟩,ram,not3⟩ := s.index_two
  have nb : ¬ IsUnit b := fun u => (u.map
    (aeval (values z) : MvPolynomial (TgtIdx α β a) k →ₐ[k] K)).ne_zero
      ((hb b).mpr (dvd_refl b))
  have nf : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at ram
    exact not3 (ram.symm ▸ dvd_zero _)
  intro one
  refine not_a_fraction _ b f nb nf ?_ ram (C.ratio one f)
  intro r
  rw [← hf,← hb]
  exact (congrArg (· = 0) (eval_pullback z r)).to_iff

end Schubert.Sheets
