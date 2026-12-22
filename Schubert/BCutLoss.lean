module

public import Schubert.BCutData
public import Schubert.PenAvoid
public import Schubert.DenseFrameConverse

@[expose] public section

/-! # Two polynomial exclusions in a marked frame chart

A generic tuple misses the image of a coordinate hyperplane under a
polynomial map whose source has no more coordinates than its target.
The two applications exclude a zero marked coefficient and a direction
that belongs to the sum of the solution and its moving input.
-/

noncomputable section
namespace Schubert.BCut
open FrameMap MvPolynomial Matrix Intrinsic FrameInputs ChartInputs
open scoped Classical

private theorem misses_face {S T : Type} [Fintype S] [Fintype T]
    (f : T → MvPolynomial S ℂ) (bound : Fintype.card S ≤ Fintype.card T) (j : S) :
    ∃ p : MvPolynomial T ℂ, p ≠ 0 ∧
      ∀ x : S → ℂ, x j = 0 → aeval (fun t => aeval x (f t)) p = 0 := by
  let test (t : T) : MvPolynomial (T ⊕ S) ℂ := X (.inl t) - rename Sum.inr (f t)
  let F := Insert.insert (X (.inr j)) (Set.range test)
  have avoid (K : Type) [Field K] [Algebra ℂ K] (y : T ⊕ S → K)
      (h : AlgebraicIndependent ℂ (y ∘ Sum.inl)) : ∃ q ∈ F, aeval y q ≠ 0 := by
    by_contra! bad
    have he : (fun t => aeval (y ∘ Sum.inr) (f t)) = y ∘ Sum.inl := by
      funext t
      have ht := bad (test t) (Or.inr (Set.mem_range_self t))
      rw [show test t = _ from rfl,map_sub,aeval_X,aeval_rename,sub_eq_zero] at ht
      exact ht.symm
    have hi := independent_of_polynomial f (y ∘ Sum.inr) (he.symm ▸ h) bound
    have zero := bad (X (.inr j)) (Or.inl rfl)
    rw [aeval_X] at zero
    exact hi.ne_zero j zero
  obtain ⟨p,np,ok⟩ := PenAvoid.eliminate Sum.inl F avoid
  refine ⟨p,np,fun x hx => ?_⟩
  by_contra hn
  let y := Sum.elim (fun t => aeval x (f t)) x
  obtain ⟨q,hq,nq⟩ := ok ℂ y hn
  apply nq
  rcases hq with rfl | ⟨t,rfl⟩
  · rw [aeval_X]
    exact hx
  · rw [show test t = _ from rfl,map_sub,aeval_X,aeval_rename,sub_eq_zero]
    rfl

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
  (total : ∑ j, a j = Fintype.card α * Fintype.card β)

include cap total in
theorem marks_open :
    ∃ R : MvPolynomial (TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ z : SFrame ℂ α β a, aeval (values z) R ≠ 0 → ∀ j, entries z j ≠ 0 := by
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  choose p np ok using misses_face (polynomials ℂ α β a) (sizes_eq e).ge
  refine ⟨∏ j, p j, Finset.prod_ne_zero_iff.mpr (fun j _ => np j),fun z hz j hj => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hz
  have h := ok j (entries z) hj
  rw [eval_polynomials] at h
  exact hz j (Finset.mem_univ _) h

private abbrev Param (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :=
  SrcIdx α β a ⊕ α ⊕ Option (Fin (Fintype.card β - a i))

/-- If a vector belongs to the sum, its lower coordinates are the sum
of its upper coordinates acted on by the graph matrix and a vector in
the projected tail. The extra parameter at none is unused. -/
private def withVector (i : ι) :
    TgtIdx α β a ⊕ α ⊕ β → MvPolynomial (Param α β a i) ℂ
  | .inl j => rename Sum.inl (polynomials ℂ α β a j)
  | .inr (.inl r) => X (.inr (.inl r))
  | .inr (.inr s) =>
      (∑ r, X (.inl (.inr (.inl (s,r)))) * X (.inr (.inl r))) +
      ∑ k, X (.inl (.inl (.inr (⟨i,k⟩,s)))) * X (.inr (.inr (some k)))

include pos cap total in
theorem sum_open (i : ι) :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ α ⊕ β) ℂ, R ≠ 0 ∧
      ∀ (z : SFrame ℂ α β a) (u : Ambient ℂ α β),
        aeval (Sum.elim (values z) (Reindex.coord u)) R ≠ 0 →
        u ∉ graph z ⊔ planes (forget z) i := by
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have bound : Fintype.card (Param α β a i) ≤ Fintype.card (TgtIdx α β a ⊕ α ⊕ β) := by
    unfold Param
    rw [Fintype.card_sum,Fintype.card_sum (α:=α),Fintype.card_option,Fintype.card_fin]
    conv_rhs => rw [Fintype.card_sum,Fintype.card_sum (α:=α),sizes_eq e]
    have := pos i
    have := cap i
    omega
  obtain ⟨p,np,ok⟩ := misses_face (withVector (α:=α) (β:=β) (a:=a) i)
    bound (.inr (.inr none))
  refine ⟨p,np,fun z u hn hu => ?_⟩
  have ex : ∃ w, u.2 = z.1.1 *ᵥ u.1 + z.2.2.2 i *ᵥ w := by
    obtain ⟨v,hv,_,⟨⟨t,w⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨w + t • z.1.2 i,?_⟩
    rw [← sub_eq_iff_eq_add']
    change project z.1.1.mulVecLin (v + frame (forget z) i (t,w)) = _
    rw [map_add,(mem_graph _ _).mp hv,zero_add,project_frame]
  obtain ⟨w,hw⟩ := ex
  let x : Param α β a i → ℂ :=
    Sum.elim (entries z) (Sum.elim u.1 (fun j => j.elim 0 w))
  have eq : (fun j => aeval x (withVector (a:=a) i j)) =
      Sum.elim (values z) (Reindex.coord u) := by
    funext j
    rcases j with j | r | s
    · rw [withVector,aeval_rename]
      exact congrFun (eval_polynomials (k:=ℂ) z) j
    · exact aeval_X _ _
    · simp only [withVector,map_add,map_sum,map_mul,aeval_X]
      exact congrFun hw.symm s
  have zero := ok x rfl
  rw [eq] at zero
  exact hn zero

end Schubert.BCut
