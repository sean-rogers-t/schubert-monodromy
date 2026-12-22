module

public import Schubert.SpecialChern
public import Schubert.DimensionProblem
public import Schubert.IntersectionSimple
public import Schubert.UnmarkedJacobian

@[expose] public section

/-!
# Direct theorem with the reduced branch and both zero-cycle degrees

The hypotheses refer only to the dimensions and the list of conditions.
On the transverse locus the actual degree is d by d simple points.
On one open dense part of the branch it is still d by d−1 points,
one having length two. The cycle uses the stalks before reduction.
-/

noncomputable section
namespace Schubert.Special
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Global Relative Divisorial Presentation Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- These are the reduced closed subschemes of the marked and input
schemes. The isomorphism on a dense open is induced by projection. -/
def ReducedDivisor (α β : Type) [Fintype α] [Fintype β] (a : ι → ℕ) : Prop :=
  ∃ (C D : Scheme.{0}) (_ : IsIntegral C) (_ : IsIntegral D)
    (j : C ⟶ Relative.Marked ℂ α β a) (i : D ⟶ Relative.Base ℂ α β a) (r : C ⟶ D),
    IsClosedImmersion j ∧ Set.range j = closure (ramificationSet ℂ α β a) ∧
    IsClosedImmersion i ∧ Set.range i = closure (branchSet ℂ α β a) ∧
    Order.coheight (j (genericPoint C)) = 1 ∧ Order.coheight (i (genericPoint D)) = 1 ∧
    r ≫ i = j ≫ Relative.projection ℂ α β a ∧ IsProper r ∧ Surjective r ∧
    (∃ U : D.Opens, genericPoint D ∈ U ∧ Dense (U : Set D) ∧ IsIso (r ∣_ U)) ∧
    Scheme.IsRationalOver (j ≫ Relative.toField ℂ α β a) ∧
    Scheme.IsRationalOver (i ≫ (prod.fst : Relative.Base ℂ α β a ⟶ Spec ↧ℂ))

/-- The inclusion used below cuts out the intersection of all the
unmarked determinantal conditions on local test rings, by
Intersection.minors. -/
def DegreeAt (B : Space α β a) (d : ℕ) : Prop :=
  IsClosedImmersion (Intersection.inclusion B) ∧
  ∃ _ : IsFinite (Intersection.toField B),
    letI := Cycles.finite_source (Intersection.toField B)
    AlgebraicCycle.degree (Intersection.toField B)
      (Cycles.fundamental (Intersection.toField B)) = d

def BranchCycles (α β : Type) [Fintype α] [Fintype β] (a : ι → ℕ) (d : ℕ) : Prop :=
  ∃ V : (Relative.Base ℂ α β a).Opens, V ≤ finiteOpen ℂ α β a ∧
    let U := {B : Space α β a | inputPoint (a:=a) B ∈ V ∧ ¬ Transverse (a:=a) B}
    U.Nonempty ∧ IsLocallyClosed U ∧
    closure (inputPoint (a:=a) '' U) = closure (branchSet ℂ α β a) ∧
    ∀ B ∈ U, SimpleInput ℂ (a:=a) B ∧
      Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = d ∧
      DegreeAt (a:=a) B d

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk in
theorem branch_cycles {d : ℕ} (h : SimpleBranch α β a d) : BranchCycles α β a d := by
  obtain ⟨_,_,_,V,le,ne,lc,cl,all⟩ := h
  refine ⟨V,le,ne,lc,cl,?_⟩
  intro B hb
  obtain ⟨_,num,_,s⟩ := all B hb
  have fin := le hb.1
  exact ⟨s,num,Intersection.closed B (Nat.add_pos_left hk _) fin,
    Intersection.finite_of_open B fin,(Intersection.simple_degree B hk fin s).trans num⟩

include hk hm cap total in
theorem transverse_degree (B : Locus α β a) :
    DegreeAt (a:=a) B.val (number (Fintype.card α) (Fintype.card β) a) := by
  have h := Intersection.etale B.val hk cap total B.property
  exact ⟨Intersection.closed B.val (Nat.add_pos_left hk _) h.2.2,h.1,
    (Intersection.degree B.val hk hm cap total B.property).trans (count hk hm cap total ℂ)⟩

include hk hm pos cap total in
theorem reduced (hd : 1 < number (Fintype.card α) (Fintype.card β) a) :
    ReducedDivisor α β a := by
  rw [← count hk hm cap total ℂ] at hd
  obtain ⟨C,D,ic,id',j,i,r,cj,rj,ci,ri,hj,hi,eq,pr,su,op,_,rc,rd,_⟩ :=
    reduced_branch ℂ hk hm pos cap total hd
  exact ⟨C,D,ic,id',j,i,r,cj,rj,ci,ri,hj,hi,eq,pr,su,op,rc,rd⟩

include hk hm pos cap total in
/-- The direct theorem. For the finer degree-one criterion and the
unique multiple of the rectangular class see Special.main. -/
theorem direct :
    letI : NeZero (Fintype.card α) := ⟨hk.ne'⟩
    let k := Fintype.card α
    let m := Fintype.card β
    let d := number k m a
    integrate k m (∏ i, sigma k m (a i)) = (d : ℤ) ∧ 0 < d ∧
    FullAction α β a d ∧
    (∀ B : Locus α β a, DegreeAt (a:=a) B.val d) ∧
    (d = 1 → branchSet ℂ α β a = ∅ ∧ Etale (Relative.projection ℂ α β a ∣_ finiteOpen ℂ α β a)) ∧
    (1 < d → ReducedDivisor α β a ∧ SimpleBranch α β a d ∧ BranchCycles α β a d) := by
  let : NeZero (Fintype.card α) := ⟨hk.ne'⟩
  obtain ⟨deg,_,hp,_,act,_,one,many⟩ := main hk hm pos cap total
  exact ⟨deg,hp,act,transverse_degree hk hm cap total,one,fun hd =>
    ⟨reduced hk hm pos cap total hd,many hd,branch_cycles hk (many hd)⟩⟩

end Schubert.Special
