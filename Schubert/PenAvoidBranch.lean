module

public import Schubert.PenAvoidOpen
public import Schubert.PenAvoidGood
public import Schubert.AnalyticBranch

@[expose] public section

/-! # Every nontransverse member of a generic pencil is a simple branch input

An open meeting the irreducible branch divisor contains its generic
point. Removing just the remaining branch points from the finite locus
therefore removes no point of codimension at most one. At infinity the
tuple itself is generic, so one can require transversality there.
-/

noncomputable section
namespace Schubert.PenAvoid
open AlgebraicGeometry MvPolynomial FrameMap FrameInputs Intrinsic Global Divisorial
open Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem branch_open (V : (Relative.Base ℂ α β a).Opens)
    (meets : (branchSet ℂ α β a).Nonempty → (branchSet ℂ α β a ∩ (V : Set _)).Nonempty) :
    ∃ U : (Relative.Base ℂ α β a).Opens,
      (∀ b : Relative.Base ℂ α β a, Order.coheight b ≤ 1 → b ∈ U) ∧
      U ≤ Relative.finiteOpen ℂ α β a ∧
      ∀ b ∈ branchSet ℂ α β a, b ∈ U → b ∈ V := by
  let Y := Relative.Base ℂ α β a
  let W : Y.Opens := ⟨{b | ∃ D : Y.Opens, b ∈ D ∧ Etale (Relative.projection ℂ α β a ∣_ D)},
    by
      apply isOpen_iff_forall_mem_open.mpr
      rintro b ⟨D,h,e⟩
      exact ⟨D,fun z hz => ⟨D,hz,e⟩,D.isOpen,h⟩⟩
  refine ⟨Relative.finiteOpen ℂ α β a ⊓ (W ⊔ V),?_,inf_le_left,?_⟩
  · intro b hb
    have fin : b ∈ Relative.finiteOpen ℂ α β a := by
      by_contra h
      exact (show ¬ (2 : ℕ∞) ≤ 1 from by norm_num)
        ((Relative.nonfinite_codimension ℂ hk hm cap total b h).trans hb)
    refine ⟨fin,or_iff_not_imp_left.mpr ?_⟩
    intro out
    have br := (branch_iff ℂ b).mpr ⟨fin,out⟩
    obtain ⟨z,hz,hv⟩ := meets ⟨b,br⟩
    rcases branch_dichotomy ℂ hk hm pos cap total with ⟨empty,_⟩ | ⟨_,_,x,_,_,g,_,cx⟩
    · exact (Set.notMem_empty b (empty ▸ br)).elim
    let c := Relative.projection ℂ α β a x
    have hc : c ∈ V := (g.specializes (subset_closure hz)).mem_open V.isOpen hv
    have le : b ≤ c := Scheme.le_iff_specializes.mpr (g.specializes (subset_closure br))
    have he : b = c := by
      by_contra h
      have lt : b < c := lt_of_le_not_ge le (fun rev => h
        ((Scheme.le_iff_specializes.mp rev).antisymm (Scheme.le_iff_specializes.mp le)).eq)
      have low := Order.coheight_add_one_le lt
      change Order.coheight c = 1 at cx
      rw [cx] at low
      exact (show ¬ (1 : ℕ∞) + 1 ≤ 1 from by norm_num) (low.trans hb)
    exact he.symm ▸ hc
  · intro b hb h
    exact (show b ∈ W ∨ b ∈ V from h.2).resolve_left ((branch_iff ℂ b).mp hb).2

/-- The geometric conclusion at one input. The critical solution has
local algebra the dual numbers, as recorded by `SimpleInput`. -/
def BranchGood (hk : 0 < Fintype.card α) (B : Space α β a) : Prop :=
  inputPoint (a := a) B ∈ Relative.finiteOpen ℂ α β a ∧
    (¬ Transverse (a := a) B →
      SimpleInput ℂ (a := a) B ∧
      (∃! H : Solutions (Fintype.card α) (underlying B), ¬ Regular H.val (underlying B)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount ℂ α β a hk)

include hk hm pos cap total in
theorem simple_open :
    ∃ U : (Relative.Base ℂ α β a).Opens,
      (∀ b : Relative.Base ℂ α β a, Order.coheight b ≤ 1 → b ∈ U) ∧
      ∀ B : Space α β a, inputPoint (a := a) B ∈ U → BranchGood (a := a) hk B := by
  by_cases hd : 1 < sheetCount ℂ α β a hk
  · obtain ⟨V,hV,⟨B,hB⟩,_,_,simple⟩ := branch_inputs hk hm pos cap total hd
    obtain ⟨U,all,fin,le⟩ := branch_open hk hm pos cap total V (fun _ =>
      ⟨_,(branch_iff_nontransverse hk cap total B).mpr ⟨hV hB.1,hB.2⟩,hB.1⟩)
    refine ⟨U,all,fun D h => ⟨fin h,fun nt => ?_⟩⟩
    have br := (branch_iff_nontransverse hk cap total D).mpr ⟨fin h,nt⟩
    obtain ⟨_,num,one,sd⟩ := simple D ⟨le _ br h,nt⟩
    exact ⟨sd,one,num⟩
  · have empty := mt (degree_classification ℂ hk hm pos cap total).2.2.mpr hd
    obtain ⟨U,all,fin,_⟩ := branch_open hk hm pos cap total ⊤ (fun h => (empty h).elim)
    refine ⟨U,all,fun B h => ⟨fin h,fun nt => ?_⟩⟩
    exact (empty ⟨_,(branch_iff_nontransverse hk cap total B).mpr ⟨fin h,nt⟩⟩).elim

include hk hm cap total in
theorem transverse_infty (e : TgtIdx α β a → Prop) [DecidablePred e] :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ x v : TgtIdx α β a → ℂ, aeval (Sum.elim x v) R ≠ 0 →
        let F := (tEquiv (a := a)).symm (infty e x v)
        ∃ j : ∀ i, Function.Injective (frame F i), Transverse (a := a) (inputPoints F j) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨x,hx⟩ := exists_independent ℚ ℂ (TgtIdx α β a)
  have hi : AlgebraicIndependent ℚ (tEquiv (a := a) ((tEquiv (a := a)).symm x)) := by
    rwa [LinearEquiv.apply_symm_apply]
  obtain ⟨j,hj⟩ := (goodOfBase hk hm cap total ⟨_,hi⟩).property
  obtain ⟨p,hp,h⟩ := spread hk (unbranched ℂ α β a) x
    ⟨j,(transverse_iff ℂ hk cap total _).mp hj⟩
  obtain ⟨R,hR,ev⟩ := infty_open e p (fun he => hp (by rw [he,map_zero]))
  refine ⟨R,hR,fun x v hn => ?_⟩
  rw [ev] at hn
  obtain ⟨i,hi⟩ := h ℂ _ hn
  exact ⟨i,(transverse_iff ℂ hk cap total _).mpr hi⟩

include hk hm pos cap total in
/-- One nonempty principal open of pairs of raw frame tuples suffices for
the finite locus, simple branching at all nontransverse affine members,
and transversality at infinity. No degree hypothesis is needed. -/
theorem avoid_branch (e : TgtIdx α β a → Prop) [DecidablePred e] :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ x v : TgtIdx α β a → ℂ, aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : ℂ, let F := (tEquiv (a := a)).symm (affine e x v t)
          ∃ j : ∀ i, Function.Injective (frame F i),
            let B := inputPoints F j
            inputPoint (a := a) B ∈ Relative.finiteOpen ℂ α β a ∧
              (¬ Transverse (a := a) B →
                SimpleInput ℂ (a := a) B ∧
                (∃! H : Solutions (Fintype.card α) (underlying B), ¬ Regular H.val (underlying B)) ∧
                Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount ℂ α β a hk)) ∧
        (let F := (tEquiv (a := a)).symm (infty e x v)
          ∃ j : ∀ i, Function.Injective (frame F i), Transverse (a := a) (inputPoints F j)) := by
  obtain ⟨U,all,good⟩ := simple_open hk hm pos cap total
  obtain ⟨P,hP,h⟩ := avoid_open hk hm pos U all e
  obtain ⟨Q,hQ,g⟩ := transverse_infty hk hm cap total e
  refine ⟨P * Q,mul_ne_zero hP hQ,fun x v hn => ?_⟩
  rw [map_mul] at hn
  refine ⟨fun t => ?_,g x v (right_ne_zero_of_mul hn)⟩
  obtain ⟨i,hi⟩ := (h ℂ x v (left_ne_zero_of_mul hn)).1 t
  exact ⟨i,good _ hi⟩

end Schubert.PenAvoid
