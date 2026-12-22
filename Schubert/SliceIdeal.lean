module

public import Schubert.Cut

@[expose] public section

/-! # Equations for the Grassmannian target and its incidence preimage

At a centered chart the two ideals impose the normalization p F = 1,
on the target and on the frame output of the source, respectively.
The morphism on coordinate rings is substitution by the actual frame map.
-/

noncomputable section
namespace Schubert.Descent
open FrameMap GrassIncidence Jet MvPolynomial

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
  {γ : ι → Type*} {a : ι → ℕ}
  (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (z : SFrame K α β a) [DecidableEq (TgtIdx α β a)]

abbrev Src (K α β : Type*) [Field K] [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  MvPolynomial (SrcIdx α β a) K

abbrev Tgt (K α β : Type*) [Field K] [Fintype β] {ι : Type*} (a : ι → ℕ) :=
  MvPolynomial (TgtIdx α β a) K

def targetI : Ideal (Tgt K α β a) :=
  Ideal.span (Set.range (constraints (P (a:=a) s (forget z)) X (values z)))

def sourceI : Ideal (Src K α β a) :=
  Ideal.span (Set.range (constraints (P (a:=a) s (forget z)) (polynomials K α β a) (values z)))

omit [Fintype ι] [DecidableEq (TgtIdx α β a)] in
theorem base_X (j : TgtIdx α β a) : evalK (values z) (X j) = values z j := aeval_X _ _

theorem targetI_le : targetI s z ≤ RingHom.ker (evalK (values z)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact eval_constraints_of_base _ _ _ _ (base_X z) i

theorem sourceI_le : sourceI s z ≤ RingHom.ker (evalK (entries z)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact eval_constraints_of_base _ _ _ _ (poly_base z) i

theorem pull_constraints (i : TgtIdx α β a) :
    aeval (polynomials K α β a) (constraints (P (a:=a) s (forget z)) X (values z) i) =
      constraints (P (a:=a) s (forget z)) (polynomials K α β a) (values z) i := by
  simp only [constraints,map_sum,map_mul,map_sub,aeval_C,aeval_X,algebraMap_eq]

theorem slice_pull :
    Ideal.map (aeval (polynomials K α β a) : Tgt K α β a →ₐ[K] Src K α β a)
      (targetI s z) = sourceI s z := by
  rw [targetI,sourceI,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext (pull_constraints s z))

end Schubert.Descent
