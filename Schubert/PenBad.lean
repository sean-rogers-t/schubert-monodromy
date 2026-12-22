module

public import Schubert.PenMemberBasic
public import Schubert.PenVertical
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

/-!
# Actual nontransverse members of a pencil

The polynomial certificate can exclude extra transverse members. Its
zeros bound the set of nontransverse members from above. In degree
greater than one an actual nontransverse member must exist, since
otherwise the vertical action would factor through the simply connected
complex line.
-/

noncomputable section
namespace Schubert.PenBad
open PenFlag PenMember FrameMap Analytic Global PenMotion PenPresent PenTopo MvPolynomial

private theorem trivial {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (cov : IsCoveringMap p) (f : C(ℂ,B)) (z : ℂ) (h : Full cov f z) :
    Subsingleton (p ⁻¹' {f z}) := by
  classical
  constructor
  intro a b
  obtain ⟨γ,hγ⟩ := h (Equiv.swap a b)
  have eq := act_homotopic cov f (SimplyConnectedSpace.paths_homotopic γ (Path.refl z))
  rw [hγ, act_refl] at eq
  exact (Equiv.swap_apply_left a b).symm.trans (Equiv.Perm.ext_iff.mp eq a) |>.symm

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v)
    {p : MvPolynomial (TgtIdx α β a) ℚ} {R : MvPolynomial (Coeff α β a) ℚ}

private theorem finite_bad (ok : Valid p)
    (lab : LocalLabels (PenFamily.G (slots α β a i) p R))
    (mem : aeval (Sum.elim x v) R ≠ 0) :
    {t : ℂ | ¬ Transverse (a:=a) (member i x v h (some t))}.Finite := by
  let b : PenFamily.S R := ⟨Sum.elim x v,mem⟩
  obtain ⟨U,hu,I,fin,r,_,_,hr⟩ := lab b
  apply (Set.finite_range (fun j => r j b)).subset
  intro t ht
  by_contra out
  have good := (hr b (mem_of_mem_nhds hu) t).mpr (fun j e => out ⟨j,e.symm⟩)
  obtain ⟨_,tr⟩ := ok _ good
  exact ht tr

variable [Fintype ι] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (pos : ∀ i, 0 < a i)

include hk hm cap total pos

private theorem nonempty_bad (np : p ≠ 0) (ok : Valid p) (nr : R ≠ 0)
    (lab : LocalLabels (PenFamily.G (slots α β a i) p R))
    (zero : ∀ b : PenFamily.S R, PenFamily.G (slots α β a i) p R b 0)
    (mem : aeval (Sum.elim x v) R ≠ 0) (hd : 1 < Divisorial.sheetCount ℂ α β a hk) :
    {t : ℂ | ¬ Transverse (a:=a) (member i x v h (some t))}.Nonempty := by
  by_contra empty
  have tr (t : ℂ) : Transverse (a:=a) (member i x v h (some t)) :=
    Classical.byContradiction (fun nt => empty ⟨t,nt⟩)
  let e := slots α β a i
  let b : PenFamily.S R := ⟨Sum.elim x v,mem⟩
  let w : Total (PenFamily.G e p R) := ⟨(b,0),zero b⟩
  let F (t : ℂ) : Good α β a :=
    ⟨family i x v (some t),(pencil_of_adapted i h).inj (some t),tr t⟩
  have cf : Continuous F :=
    (target_continuous ((PenFamily.continuous_y e).comp
      (continuous_const (y:=b.val) |>.prodMk (continuous_id (X:=ℂ))))).subtype_mk _
  let f : C(ℂ,Locus α β a) := ⟨present ∘ F,continuous_present.comp cf⟩
  let j : C({t // PenFamily.G e p R b t},ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  let c := transverseCover hk hm cap total
  have full : Full c (f.comp j) (vertical w) := on_each_line hk hm cap total pos i np ok nr lab w
  have sub := trivial c f (j (vertical w)) (full_comp c f j _ full)
  let B := f (j (vertical w))
  have := (number hk hm cap total B).1
  have : Finite (project α β a ⁻¹' {B}) := Finite.of_equiv _ (solutions B).symm
  have count : Nat.card (project α β a ⁻¹' {B}) = Divisorial.sheetCount ℂ α β a hk :=
    (Nat.card_congr (solutions B)).trans (number hk hm cap total B).2
  exact hd.not_ge (count ▸ Finite.card_le_one_iff_subsingleton.mpr sub)

/-- The nontransverse affine parameters form a finite set. In degree
greater than one the set is nonempty, for each chosen moving input. -/
theorem open_bad (i : ι) [DecidablePred (slots α β a i)] :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v), aeval (Sum.elim x v) R ≠ 0 →
        let S := {t : ℂ | ¬ Transverse (a:=a) (member i x v h (some t))}
        S.Finite ∧ (1 < Divisorial.sheetCount ℂ α β a hk → S.Nonempty) := by
  obtain ⟨p,np,ok⟩ := PenAvoid.nonempty_good hk hm cap total
  obtain ⟨R,nr,lab,zero⟩ := PenFamily.family (slots α β a i) p np
  refine ⟨MvPolynomial.map (algebraMap ℚ ℂ) R,?_,fun x v h hx => ?_⟩
  · exact fun bad => nr (MvPolynomial.map_injective (algebraMap ℚ ℂ)
      (algebraMap ℚ ℂ).injective (bad.trans (map_zero _).symm))
  rw [aeval_eq_eval,eval_map] at hx
  have mem : aeval (Sum.elim x v) R ≠ 0 := hx
  exact ⟨finite_bad i x v h ok lab mem,
    nonempty_bad i x v h hk hm cap total pos np ok nr lab zero mem⟩

end Schubert.PenBad
