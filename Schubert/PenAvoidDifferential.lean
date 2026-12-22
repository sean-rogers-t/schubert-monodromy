module

public import Schubert.PenAvoidAugment
public import Schubert.PenSimpleAugmented

@[expose] public section

/-! # The pencil direction at every branch member

Take the product of the exceptional polynomials for the finitely many
permutations. At each nontransverse member use a chart at the unique
critical solution. Its differential misses the actual pencil velocity.
-/

noncomputable section
namespace Schubert.PenAvoid
open MvPolynomial FrameMap FrameInputs Intrinsic Global Reindex Divisorial Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (e : TgtIdx α β a → Prop) [DecidablePred e]

include cap total in
theorem all_charts :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ x v : TgtIdx α β a → ℂ, aeval (Sum.elim x v) R ≠ 0 → NoTangency e x v := by
  classical
  obtain ⟨sq⟩ := Augmented.exists_equiv a cap total
  choose P ne good using fun σ : Equiv.Perm (TgtIdx α β a) => PenSimple.transverse ℂ sq σ e
  refine ⟨∏ σ, P σ,Finset.prod_ne_zero_iff.mpr (fun σ _ => ne σ),?_⟩
  intro x v hn σ
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  exact good σ x v (hn σ (Finset.mem_univ _))

theorem all_augmented :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ x v : TgtIdx α β a → ℂ, aeval (Sum.elim x v) R ≠ 0 → CoversTangents e x v := by
  classical
  choose P ne good using fun σ : Equiv.Perm (TgtIdx α β a) => PenSimple.augmented ℂ σ e
  refine ⟨∏ σ, P σ,Finset.prod_ne_zero_iff.mpr (fun σ _ => ne σ),?_⟩
  intro x v hn σ
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  exact good σ x v (hn σ (Finset.mem_univ _))

include hk hm pos cap total in
theorem avoid_differential :
    ∃ R : MvPolynomial (TgtIdx α β a ⊕ TgtIdx α β a) ℂ, R ≠ 0 ∧
      ∀ x v : TgtIdx α β a → ℂ, aeval (Sum.elim x v) R ≠ 0 →
        (∀ t : ℂ, let F := (tEquiv (a := a)).symm (affine e x v t)
          ∃ j : ∀ i, Function.Injective (frame F i),
            let B := inputPoints F j
            inputPoint (a := a) B ∈ Relative.finiteOpen ℂ α β a ∧
              (¬ Transverse (a := a) B →
                SimpleInput ℂ (a := a) B ∧
                Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount ℂ α β a hk ∧
                ∃ H : Solutions (Fintype.card α) (underlying B),
                  ¬ Regular H.val (underlying B) ∧
                  (∀ G : Solutions (Fintype.card α) (underlying B),
                    G ≠ H → Regular G.val (underlying B)) ∧
                  ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
                    (z : SFrame ℂ α β a),
                    forget z = rearrange F p q ∧
                    H.val.map (Reindex.rows ℂ p).toLinearMap = graph z ∧
                    (∀ i, z.2.1 i ≠ 0) ∧ ¬ Function.Surjective (differential z) ∧
                    rearrange ((tEquiv (a := a)).symm (fun j => if e j then v j else 0)) p q ∉
                      LinearMap.range (differential z) ∧
                    (∀ u : Target ℂ α β (fun i => Fintype.card β - a i),
                      ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w =
                        u + s • rearrange ((tEquiv (a := a)).symm
                          (fun j => if e j then v j else 0)) p q))) ∧
        (let F := (tEquiv (a := a)).symm (infty e x v)
          ∃ j : ∀ i, Function.Injective (frame F i), Transverse (a := a) (inputPoints F j)) := by
  obtain ⟨P,hP,good⟩ := avoid_branch hk hm pos cap total e
  obtain ⟨Q,hQ,charts⟩ := all_charts cap total e
  obtain ⟨R,hR,aug⟩ := all_augmented e
  refine ⟨P * (Q * R),mul_ne_zero hP (mul_ne_zero hQ hR),fun x v hn => ?_⟩
  rw [map_mul,map_mul] at hn
  obtain ⟨branch,last⟩ := good x v (left_ne_zero_of_mul hn)
  refine ⟨fun t => ?_,last⟩
  obtain ⟨inj,fin,crit⟩ := branch t
  refine ⟨inj,fin,fun nt => ?_⟩
  obtain ⟨simple,⟨H,hs,uniq⟩,num⟩ := crit nt
  obtain ⟨p,q,z,hz,hg,marks,sing⟩ := critical_pivot cap total _ inj H hs
  refine ⟨simple,num,H,hs,fun G h => ?_,p,q,z,hz,hg,marks,sing,?_,?_⟩
  · exact Classical.byContradiction fun bad => h (uniq G bad)
  · exact outside_range e (charts x v (left_ne_zero_of_mul (right_ne_zero_of_mul hn))) t p q z hz sing
  · exact covers_chart e (aug x v (right_ne_zero_of_mul (right_ne_zero_of_mul hn))) t p q z hz

end Schubert.PenAvoid
