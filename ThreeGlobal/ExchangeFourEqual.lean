module

public import ThreeGlobal.ExchangeFourPair
public import ThreeGlobal.ExchangeAlgorithmWrapLabels

/-! The balanced four equal rows realize a single symmetric action.
Extra zero conditions have arbitrary labels with independent flags. -/

@[expose] public section
namespace ThreePlane.Compute.Four

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri
open ThreePlane.Exchange.Simplify.Common

variable {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → Fin 2 → ℕ}

open ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ThreePlane.Cover

theorem equal (K : Type) [Field K] [CharZero K] (s : Shape a (2+m) m)
    (flat : ∀ i, a i 1 = 0) (card : (active a).card = 4)
    (half : ∀ i ∈ active a, weight a i + weight a i = m) :
    ∃ b : ℕ, 0 < b ∧ m = b+b ∧ genericDegree K (2+m) m a = b+1 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (active a).card by omega)
  let b := weight a p
  have hb : 0 < b := mem_active.mp hp
  have hm : m = b+b := (half p hp).symm
  refine ⟨b,hb,hm,?_⟩
  let J := {i // i ∉ active a}
  let z : J → Fin 0 → ℕ := fun _ i => i.elim0
  have sz : Shape z 0 0 := ⟨rfl,fun _ i => i.elim0,fun _ i => i.elim0,by simp⟩
  let L := AlgebraicClosure K
  have t : Tower (geometricAction L 0 0 z) [] := by
    refine .point ⟨⟨⊥,Submodule.finrank_eq_zero.mpr rfl,fun _ i => i.elim0⟩,?_⟩
    exact fun X => Subtype.ext (Submodule.finrank_eq_zero.mp X.property.1)
  let d : Fin 4 ≃ ↥(active a) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])).symm
  let e : Fin 4 ⊕ J ≃ ι := (Equiv.sumCongr d (Equiv.refl J)).trans
    (Equiv.sumCompl (fun i => i ∈ active a))
  have labels : ∀ i, a (e i) = Realize.parts z 0 (b+1) 1 i := by
    rintro (i|i) <;> funext j
    · have he := half (d i) (d i).property
      rw [weight,flat,Nat.sub_zero] at he
      have ha : a (d i) 0 = b := by omega
      change a (d i) j = Realize.outer 0 0 (b+1) 1 i j
      fin_cases j <;> simp [Realize.outer,Realize.rectangle,ha,flat]
    · have hz := mt (mem_active (a := a) (i := i.val)).mpr i.property
      rw [weight,flat,Nat.sub_zero] at hz
      change a i.val j = Realize.pad 2 (z i) j
      have ha : a i.val 0 = 0 := by omega
      fin_cases j <;> simp [Realize.pad,ha,flat]
  have y := Algorithm.Extension.tower_wrap sz t (N := b+1) (j := 1) (by decide) (by omega)
  have q := Realize.shape sz (N := b+1) (u := 1) (by omega)
  have hn : 0 + (b+1 + (b+1)) = 2+m := by omega
  have hw : Realize.width 0 (b+1) 1 = m := by simp [Realize.width,hm]
  rw [hw,hn] at q y
  obtain ⟨_,u⟩ := Algorithm.Extension.relabel L q s e labels
  obtain ⟨_,v,_⟩ := flag_constants K L s
  have dg := ((y.transfer u).transfer v.symm).degree
  simpa only [towerDegree,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Nat.choose_one_right,mul_one] using dg

end ThreePlane.Compute.Four
