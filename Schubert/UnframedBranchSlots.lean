module

public import Schubert.UnframedBranchKernel

@[expose] public section

/-!
# Rational parameters with and without frame choices

Keeping the change-of-basis parameters in the frozen slots gives a tuple
on exactly the same index type as the original frame. After removing a
single transverse free slot it generates the framed field. It is therefore
independent by transcendence degree. The normalized free coordinates left
after this deletion are a subfamily, hence themselves independent.
-/

noncomputable section
namespace Schubert.BranchChart
open FrameMap Intrinsic Matrix Module Augmented Framed MvPolynomial

variable {k K E α β ι : Type*} [Field k] [Field K] [Algebra k K] [Field E]
  [Fintype β] {a : ι → ℕ}

variable {z w : SFrame K α β a} {p : ι → α} {q : Pivots β a}


def Free (p : ι → α) (q : Pivots β a) : SrcIdx α β a → Prop
  | .inl (.inl (r,i)) => r ≠ p i
  | .inl (.inr (⟨i,_⟩,r)) => ∀ j, r ≠ q i j
  | .inr (.inl _) => True
  | .inr (.inr (.inl _)) => False
  | .inr (.inr (.inr ⟨i,r,_⟩)) => r ≠ p i

def packed (z w : SFrame K α β a) (p : ι → α) (q : Pivots β a)
    (j : SrcIdx α β a) : K := by
  classical
  exact if Free p q j then entries w j else entries z j

theorem Canonical.fixed (c : Canonical w p q) (L : IntermediateField k K)
    (l : SrcIdx α β a) (h : ¬ Free p q l) : entries w l ∈ L := by
  rcases l with ((⟨r,i⟩ | ⟨⟨i,j⟩,r⟩) | (⟨r,t⟩ | ⟨i,j⟩ | ⟨i,r,j⟩))
  · change w.2.1 i r ∈ L
    rw [not_ne_iff.mp h,c.mark]
    exact L.one_mem
  · change ¬ ∀ j, r ≠ q i j at h
    push Not at h
    obtain ⟨l,rfl⟩ := h
    change block w q i l j ∈ L
    rw [c.tail,Matrix.one_apply]
    split
    · exact L.one_mem
    · exact L.zero_mem
  · exact (h trivial).elim
  · change w.1.2 i j ∈ L
    rw [c.zero]
    exact L.zero_mem
  · change w.2.2.1 i r j ∈ L
    rw [not_ne_iff.mp h,c.lift]
    exact L.zero_mem

theorem Gauge.recover (g : Gauge z w p q) (L : IntermediateField k K)
    (norm : ∀ l, entries w l ∈ L)
    (frozen : ∀ l, ¬ Free p q l → entries z l ∈ L) :
    ∀ l, entries z l ∈ L := by
  have D (i j l) : block z q i j l ∈ L :=
    frozen (.inl (.inr (⟨i,l⟩,q i j))) (fun h => h j rfl)
  intro l
  rcases l with ((⟨r,i⟩ | ⟨⟨i,j⟩,r⟩) | (⟨r,t⟩ | ⟨i,j⟩ | ⟨i,r,j⟩))
  · change z.2.1 i r ∈ L
    rw [g.mark_eq i]
    exact L.mul_mem (frozen (.inl (.inl (p i,i))) (fun h => h rfl))
      (norm (.inl (.inl (r,i))))
  · change z.2.2.2 i r j ∈ L
    rw [g.tail_eq i, Matrix.mul_apply]
    exact L.sum_mem (fun l _ => L.mul_mem (norm (.inl (.inr (⟨i,l⟩,r)))) (D i l j))
  · change z.1.1 r t ∈ L
    rw [g.graph]
    exact norm (.inr (.inl (r,t)))
  · exact frozen _ id
  · change z.2.2.1 i r j ∈ L
    rw [g.lift_eq i,Matrix.add_apply,Matrix.mul_apply]
    exact L.add_mem
      (L.sum_mem (fun l _ => L.mul_mem (norm (.inr (.inr (.inr ⟨i,r,l⟩)))) (D i l j)))
      (L.mul_mem (norm (.inl (.inl (r,i))))
        (frozen (.inr (.inr (.inr ⟨i,p i,j⟩))) (fun h => h rfl)))

section Field
variable {σ : Type*} {x : σ → K}

theorem polynomial_mem (L : IntermediateField k K) (hx : ∀ i, x i ∈ L)
    (P : MvPolynomial σ k) : aeval x P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [aeval_C]; exact L.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p i hp => rw [map_mul,aeval_X]; exact L.mul_mem hp (hx i)

theorem transverse_mem (L : IntermediateField k K) [DecidableEq σ]
    (j : σ) (P : MvPolynomial σ k) {c : K} (hc : c ≠ 0)
    (line : ∀ t : K, aeval (Function.update x j (x j + t)) P = t * c)
    (other : ∀ i, i ≠ j → x i ∈ L) : ∀ i, x i ∈ L := by
  have evalAt (a : K) (ha : a ∈ L) : aeval (Function.update x j a) P ∈ L := by
    apply polynomial_mem
    intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      exact ha
    · rw [Function.update_of_ne hi]
      exact other i hi
  obtain ⟨slope, recover⟩ := Derivative.recover_coordinate j P c hc line
  have hzero := evalAt 0 L.zero_mem
  have hcm : c ∈ L := slope ▸ L.sub_mem (evalAt 1 L.one_mem) hzero
  intro i
  by_cases hi : i = j
  · rw [hi,recover]
    exact L.div_mem (L.neg_mem hzero) hcm
  · exact other i hi

theorem generate_top (h : Derivative.GenericDivisor k x) (L : IntermediateField k K)
    (hx : ∀ i, x i ∈ L) : L = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨p,q,hq,eq⟩ := h.generates y
  rw [(eq_div_iff hq).mpr eq]
  exact L.div_mem (polynomial_mem L hx p) (polynomial_mem L hx q)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem independent_deleted [Finite σ] {i j : σ} {y : σ → K}
    (gen : IntermediateField.adjoin k (Set.range (fun l : {l // l ≠ i} => x l)) = ⊤)
    (ind : AlgebraicIndependent k (fun l : {l // l ≠ j} => y l)) :
    AlgebraicIndependent k (fun l : {l // l ≠ i} => x l) := by
  classical
  let v := fun l : {l // l ≠ i} => x l
  let s := Set.range v
  have : Algebra.IsAlgebraic (Algebra.adjoin k s) K := by
    constructor
    intro t
    have ht : t ∈ IntermediateField.adjoin k s := by
      rw [show IntermediateField.adjoin k s = ⊤ from gen]
      exact IntermediateField.mem_top
    exact IsAlgebraic.algHom
      (IsScalarTower.toAlgHom (Algebra.adjoin k s) (IntermediateField.adjoin k s) K)
      (Algebra.IsAlgebraic.isAlgebraic ⟨t, ht⟩)
  let f : {l // l ≠ i} → {l // l ≠ j} := fun l =>
    ⟨Equiv.swap i j l.val, fun eq => l.property ((Equiv.swap i j).injective
      (eq.trans (Equiv.swap_apply_left i j).symm))⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext ((Equiv.swap i j).injective (congrArg Subtype.val h))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k v
    (ind.comp f inj).lift_cardinalMk_le_trdeg).1

end Field


abbrev Remaining (p : ι → α) (q : Pivots β a) (b : SrcIdx α β a) :=
  {l : SrcIdx α β a // Free p q l ∧ l ≠ b}

variable [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  [CharZero K] {e : (ι × β) ≃ Out α β ι a}

/-- One free coordinate can be eliminated. The three claims give
independence in the framed field, independence after forgetting the basis
parameters, and generation of the entire normalized field. -/
theorem Gauge.parameters (g : Gauge z w p q) (h : Survives k e z) :
    ∃ b, Free p q b ∧
      AlgebraicIndependent k (fun l : {l // l ≠ b} => packed z w p q l) ∧
      AlgebraicIndependent k (fun l : Remaining p q b => entries w l) ∧
      IntermediateField.adjoin k (Set.range (fun l : Remaining p q b => entries w l)) =
        IntermediateField.adjoin k (Set.range (entries w)) := by
  classical
  let : DecidableEq (Extra α β a) := Classical.typeDecidableEq _
  obtain ⟨i,j,r,hr,c,hc,line⟩ := g.transverse h
  let b : SrcIdx α β a := .inl (.inr (⟨i,j⟩,r))
  have free : Free p q b := hr
  let v := fun l : Remaining p q b => entries w l
  let x := fun l : {l // l ≠ b} => packed z w p q l
  let F := IntermediateField.adjoin k (Set.range v)
  let L := IntermediateField.adjoin k (Set.range x)
  let f : Remaining p q b → {l // l ≠ b} := fun l => ⟨l.val,l.property.2⟩
  have inj : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (fun t : {l // l ≠ b} => t.val) he)
  have eq : x ∘ f = v := by
    funext l
    exact ite_eq_left l.property.1
  have le : F ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨f l,congrFun eq l⟩
  have all : ∀ l, entries w l ∈ F := by
    refine transverse_mem F b (jacobian k (Extra α β a) e) hc line ?_
    intro l hl
    by_cases hl' : Free p q l
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨l,hl',hl⟩,rfl⟩
    · exact g.toCanonical.fixed F l hl'
  have top : L = ⊤ := by
    refine generate_top h.prime L (g.recover L (fun l => le (all l)) ?_)
    intro l hl
    have ne : l ≠ b := fun eq => hl (eq.symm ▸ free)
    exact IntermediateField.subset_adjoin _ _ ⟨⟨l,ne⟩,ite_eq_right hl⟩
  obtain ⟨l,ind,_⟩ := h.local_data.2.1
  have indep : AlgebraicIndependent k x := independent_deleted (x:=packed z w p q)
    (i:=b) (j:=l) (y:=entries z) top ind
  have indv := indep.comp f inj
  rw [eq] at indv
  refine ⟨b,free,indep,indv,le_antisymm ?_ ?_⟩
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨l,rfl⟩
    exact ⟨l.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    exact all l

end Schubert.BranchChart
