module

public import Schubert.PairParameterPath
public import Schubert.AnalyticCount
public import Schubert.MonodromyTransfer

@[expose] public section

/-!
# Simultaneous continuation of two distinct solutions

At any two independent inputs, choose two ordered pairs of distinct
solutions. Their common chart gives an interpolation of all free
parameters over the complement of a countable subset of a complex
line. This path recovers both ordered solutions with the same moving
input at every time. For equal endpoint inputs it gives a loop
realizing the required motion of the two sheets.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap Pair

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem pair_path (size : Sizes α β a) {z w z' w' : Source ℂ α β a}
    (s : projection ℂ α β a z = projection ℂ α β a w)
    (s' : projection ℂ α β a z' = projection ℂ α β a w')
    (n : w.val.1.1 ≠ z.val.1.1) (n' : w'.val.1.1 ≠ z'.val.1.1) :
    ∃ (U : Path z z') (V : Path w w'),
      ∀ t, projection ℂ α β a (U t) = projection ℂ α β a (V t) ∧
        (V t).val.1.1 ≠ (U t).val.1.1 := by
  classical
  obtain ⟨J,S,p,c,d,hc,hd⟩ := independent_chart size z.property z'.property
    (w:=w.val) (w':=w'.val) (congrArg Subtype.val s) (congrArg Subtype.val s') n n'
  obtain ⟨γ,hγ⟩ := tuple_path hc hd
  let m := fun t => Chart.move hc (γ t) (hγ t)
  have cm : Continuous m := Chart.move_continuous hc γ γ.continuous hγ
  have ok (t) := Chart.moving hc (γ t) (hγ t) z.property n
  let U : unitInterval → Source ℂ α β a := fun t => ⟨(m t).1,(ok t).1⟩
  let V : unitInterval → Source ℂ α β a := fun t => ⟨(m t).2,by
    rw [values,show forget (m t).2 = forget (m t).1 from (ok t).2.1.symm]
    exact (ok t).1⟩
  have cu : Continuous U := cm.fst.subtype_mk _
  have cv : Continuous V := cm.snd.subtype_mk _
  let M := fun x : {x : Slots J S p → ℂ // AlgebraicIndependent ℚ x} => Chart.move hc x.1 x.2
  have start : m 0 = (z.val,w.val) :=
    (congrArg M (show ⟨γ 0,hγ 0⟩ = ⟨c.parameters,hc⟩ from Subtype.ext γ.source)).trans
      (Chart.endpoints hc hc)
  have stop : m 1 = (z'.val,w'.val) :=
    (congrArg M (show ⟨γ 1,hγ 1⟩ = ⟨d.parameters,hd⟩ from Subtype.ext γ.target)).trans
      (Chart.endpoints hc hd)
  exact ⟨⟨⟨U,cu⟩,Subtype.ext (congrArg Prod.fst start),Subtype.ext (congrArg Prod.fst stop)⟩,
    ⟨⟨V,cv⟩,Subtype.ext (congrArg Prod.snd start),Subtype.ext (congrArg Prod.snd stop)⟩,
    fun t => ⟨Subtype.ext (ok t).2.1,(ok t).2.2⟩⟩

theorem graph_distinct (size : Sizes α β a) {y : Base ℂ α β a}
    {P Q : Fiber y} (h : P ≠ Q) : Q.val.val.1.1 ≠ P.val.val.1.1 := by
  intro eq
  apply h
  apply (actual size.hk size.hm size.cap size.total y).injective
  apply Subtype.ext
  change Intrinsic.graph P.val.val = Intrinsic.graph Q.val.val
  rw [Intrinsic.graph,Intrinsic.graph,eq]

theorem double_transitive (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (cov : IsCoveringMap (projection ℂ α β a)) (y : Base ℂ α β a)
    (P Q P' Q' : Fiber y) (h : P ≠ Q) (h' : P' ≠ Q') :
    ∃ γ : FundamentalGroup (Base ℂ α β a) y,
      cov.monodromyPerm y γ P = P' ∧ cov.monodromyPerm y γ Q = Q' := by
  let sz : Sizes α β a := ⟨hk,hm,cap,total⟩
  obtain ⟨U,V,H⟩ := pair_path sz (P.property.trans Q.property.symm)
    (P'.property.trans Q'.property.symm) (graph_distinct sz h) (graph_distinct sz h')
  exact pair_of_paths cov U V (fun t => (H t).1)

end Schubert.Analytic
