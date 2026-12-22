module

public import Schubert.PenSquare

@[expose] public section

/-! # Every exceptional member of a general pencil is simply branched

At an arbitrary nontransverse member use the branch and differential
avoidance certificates, without deleting any more points of that
particular pencil. The point at infinity has separately been required
to be transverse.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap FrameInputs Analytic Global MvPolynomial
  PenSolutions Intrinsic Reindex Divisorial

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v)

def affineFrame (t : ℂ) : TargetSpace α β a := family i x v (some t)

def velocity : TargetSpace α β a :=
  (tEquiv (a:=a)).symm (fun j => if slots α β a i j then v j else 0)

theorem continuous_frame : Continuous (affineFrame i x v) := by
  have ct := (tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)).symm.toContinuousLinearEquiv.continuous
  exact ct.comp ((PenFamily.continuous_y (slots α β a i)).comp
    ((continuous_const (y:=Sum.elim x v)).prodMk continuous_id))

omit [Fintype α] [Fintype ι] in
theorem affine_line (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (b s : ℂ) :
    rearrange (affineFrame i x v (b+s)) p q =
      rearrange (affineFrame i x v b) p q + s • rearrange (velocity i v) p q := by
  apply (tEquiv (a:=a)).injective
  rw [map_add,map_smul,permute_target,permute_target,permute_target]
  simp only [affineFrame,family,velocity,LinearEquiv.apply_symm_apply]
  funext j
  simp only [Function.comp_apply,PenAvoid.affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_mul,add_assoc]

/-- The count, scheme structure and analytic local description refer to
the same branch input. The unique nonregular solution is where the
two signed analytic branches coalesce. -/
def SimpleAt (d : ℕ) (b : ℂ) : Prop :=
  let B := member i x v h (some b)
  SimpleInput ℂ (a:=a) B ∧
  Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = d ∧
  ∃ H : Solutions (Fintype.card α) (underlying B),
    ¬ Regular H.val (underlying B) ∧
    (∀ G : Solutions (Fintype.card α) (underlying B), G ≠ H → Regular G.val (underlying B)) ∧
    SimpleGerm (affineFrame i x v) b d (PenSolutions.point (Y:=affineFrame i x v b) H)

def BranchControl (d : ℕ) : Prop :=
  Transverse (a:=a) (member i x v h none) ∧
  ∀ b : ℂ, inputPoint (a:=a) (member i x v h (some b)) ∈ Relative.finiteOpen ℂ α β a ∧
    (¬ Transverse (a:=a) (member i x v h (some b)) → SimpleAt i x v h d b)

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (pos : ∀ i, 0 < a i)

include hk hm cap total pos in
theorem branch_open :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v), aeval (Sum.elim x v) R ≠ 0 →
        BranchControl i x v h (sheetCount ℂ α β a hk) := by
  obtain ⟨R,nr,ok⟩ := PenAvoid.avoid_differential hk hm pos cap total (slots α β a i)
  refine ⟨R,nr,fun x v h hx => ?_⟩
  obtain ⟨members,_,tr⟩ := ok x v hx
  let Y := affineFrame i x v
  let d := sheetCount ℂ α β a hk
  have all (t : ℂ) : Lines (Y t) ∧ Finite (Solutions (Fintype.card α) (planes (Y t))) ∧
      Nat.card (Solutions (Fintype.card α) (planes (Y t))) ≤ d := by
    by_cases ht : Transverse (a:=a) (member i x v h (some t))
    · obtain ⟨fin,cnt⟩ := number hk hm cap total ⟨_,ht⟩
      exact ⟨fun H => (ht H).1,fin,cnt.le⟩
    obtain ⟨_,_,hs⟩ := members t
    obtain ⟨simple,cnt,_⟩ := hs ht
    exact ⟨simple.2.1,simple.1,(Nat.le_succ _).trans cnt.le⟩
  refine ⟨tr,fun b => ?_⟩
  obtain ⟨_,mem,hs⟩ := members b
  refine ⟨mem,fun nt => ?_⟩
  obtain ⟨simple,cnt,H,sing,reg,p,q,z,hz,hg,marks,_,miss,aug⟩ := hs nt
  refine ⟨simple,cnt,H,sing,reg,?_⟩
  apply PenSolutions.square Y b d cap total (continuous_frame i x v)
    (fun t => (pencil_of_adapted i h).inj (some t)) (fun t => (all t).1)
    (fun t => (all t).2) cnt H reg p q z (rearrange (velocity i v) p q)
    hz hg marks miss aug
  intro s
  exact (affine_line i x v p q b s).trans (by rw [hz]; rfl)

end Schubert.OneInput
