module

public import Schubert.PenShift
public import Schubert.PenArc
public import Schubert.IndependentMonodromy

@[expose] public section

/-! # A local swap through a good pencil for any moving index -/

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs Augmented MvPolynomial PenNormal PenFlag Topology
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)




include hm cap total in
theorem swap_near (pos : ∀ i, 0 < a i) (hd : 1 < Divisorial.sheetCount ℚ α β a hk)
    (i : ι) [DecidablePred (slots α β a i)]
    {R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℚ} (ne : R ≠ 0) :
    ∃ (y : TargetSpace α β a) (v : TgtIdx α β a → ℚ) (c : ℚ),
      aeval (shift (slots α β a i) v c (tEquiv (a:=a) y)) R ≠ 0 ∧
      ∀ W ∈ 𝓝 y, ∃ b : Base ℂ α β a, ∃ γ : Path b b, (∀ t, (γ t).val ∈ W) ∧
        ((covering hk hm cap total).monodromyPerm b (.of (.mk γ))).IsSwap := by
  let inv := inverse α β a
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨K,_,A,_,_,z,h,cnt⟩ := Divisorial.fold_with_count ℚ hk hm pos cap total e hd
  have eqA : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst A
  obtain ⟨φ⟩ := embeds_ring K
  let : Algebra K ℂ := φ.toAlgebra
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let d := Divisorial.sheetCount ℚ α β a hk
  obtain ⟨v,dir⟩ := FrameArc.direction h
  obtain ⟨U,inj,over,reg⟩ := companions h d hd (cnt ℂ)
  let Z : ℂ → SFrame ℂ α β a := FrameArc.lift z v
  have cont : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have fc : Continuous (forget ∘ Z) := by
    rw [show forget ∘ Z = fun t : ℂ => mapTarget ℂ (forget z) +
      t^2 • quadratic (mapSource ℂ z) (mapSource ℂ v) from funext (fun t => dir.expansion t)]
    exact continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have bad : {t | forget (Z t) ∉ independentSet α β a}.Countable := by
    apply (countable_algebraic (K:=K) (E:=ℂ)).mono
    exact fun t ht => Classical.byContradiction fun hu => ht (dir.target h hk hm hu)
  have atzero : forget (Z 0) = mapTarget ℂ (forget z) := by
    change forget (FrameArc.lift z v (0:ℂ)) = _
    rw [dir.expansion]
    simp
  obtain ⟨n,hn⟩ := PenNormal.normal h i
  obtain ⟨w,c,hw⟩ := through (slots α β a i) (tangent z) n hn
    (fun u hu _ ht => PenNormal.independent h hu ht) ne
  refine ⟨forget (Z 0),w,c,?_,?_⟩
  · have eq : tEquiv (a:=a) (mapTarget ℂ (forget z)) = algebraMap K ℂ ∘ values z := by
      funext j
      rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
    rw [atzero,eq]
    exact hw
  refine swap_of_arc_near (forget : SFrame ℂ α β a → _) (independentSet α β a)
    (cover_of_inverse hk hm cap total inv) d (count hk hm cap total) Z cont fc dir.paired
    (fun t ht eq => dir.distinct ht (congrArg (fun w => w.1.1) eq)) bad U inj
    (fun i => (over i).trans atzero.symm) ?_
  rintro _ ⟨i,rfl⟩
  exact inv _ (reg i)

end Schubert.Analytic
