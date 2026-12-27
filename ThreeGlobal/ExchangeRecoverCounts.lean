module

public import ThreeGlobal.ExchangeRecoverPairs
public import ThreeGlobal.ExchangeCount

/-!
# Reading the two integers at the bottom of a full wreath tower

Count ordered-pair orbits among related pairs, including the diagonal.
The result is the subset size plus one. Each equivalence class has
the corresponding binomial cardinality, determining the alphabet size.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Ω Q I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {e : Ω ≃ I × Y} {R : Setoid Ω}

/-- Ordered pairs inside a block of R, over all blocks. -/
abbrev Inside (R : Setoid Ω) := {p : Ω × Ω // R.r p.1 p.2}

def pairPartition (π : G →* Perm Ω) (R : Setoid Ω) : Setoid (Inside R) where
  r u v := PairOrbit π u.val.1 u.val.2 v.val.1 v.val.2
  iseqv := by
    constructor
    · exact fun _ => ⟨1,by simp,by simp⟩
    · rintro _ _ ⟨g,hx,hy⟩
      exact ⟨g⁻¹,by rw [map_inv,Perm.inv_def,← hx,symm_apply_apply],
        by rw [map_inv,Perm.inv_def,← hy,symm_apply_apply]⟩
    rintro _ _ _ ⟨g,hx,hy⟩ ⟨h,kx,ky⟩
    exact ⟨h*g,by rw [map_mul,Perm.mul_apply,hx,kx],by rw [map_mul,Perm.mul_apply,hy,ky]⟩

def pairRank (π : G →* Perm Ω) (R : Setoid Ω) : ℕ :=
  Nat.card (Quotient (pairPartition π R))

def classSize (R : Setoid Ω) (x : Ω) : ℕ := Nat.card {y // R.r x y}

def classEquiv (e : Ω ≃ I × Y) (x : Ω) : {y // (fibers e).r x y} ≃ Y where
  toFun y := (e y.val).2
  invFun t := ⟨e.symm ((e x).1,t),fibers_iff.mpr (by rw [e.apply_symm_apply])⟩
  left_inv y := Subtype.ext (e.injective (by rw [e.apply_symm_apply,fibers_iff.mp y.prop]))
  right_inv t := by simp

variable {j : ℕ} {d : Ω ≃ I × Subsets Λ j} [Fintype Λ]

theorem classSize_fibers (d : Ω ≃ I × Subsets Λ j) (x : Ω) :
    classSize (fibers d) x = (Fintype.card Λ).choose j :=
  subset_degree (classEquiv d x)

theorem Exact.pairRank_fibers [Nonempty I] (stage : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (hi : 2*j ≤ Fintype.card Λ) :
    pairRank π (fibers d) = j + 1 := by
  classical
  let f : Inside (fibers d) → Fin (j+1) := fun u =>
    ⟨((d u.val.1).2.val ∩ (d u.val.2).2.val).card,
      Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (d u.val.1).2.property)⟩
  have he (x y) : (pairPartition π (fibers d)).r x y ↔ f x = f y := by
    rw [Fin.ext_iff]
    exact stage.intersection_iff trans x.prop y.prop
  let g : Quotient (pairPartition π (fibers d)) → Fin (j+1) :=
    Quotient.lift f fun x y p => (he x y).mp p
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      exact Quotient.inductionOn₂ x y fun u v h => Quotient.sound ((he u v).mpr h)
    intro t
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨X,Y,ht⟩ := subset_intersection_occurs hi t
    refine ⟨Quotient.mk _ ⟨(d.symm (i,X), d.symm (i,Y)),fibers_pair.mpr rfl⟩,?_⟩
    apply Fin.ext
    change ((d (d.symm (i,X))).2.val ∩ (d (d.symm (i,Y))).2.val).card = t.val
    rw [d.apply_symm_apply,d.apply_symm_apply]
    exact ht
  rw [pairRank,Nat.card_congr (Equiv.ofBijective g hg),Nat.card_fin]

/-- Every candidate satisfying the two numerical equations for the
intrinsic bottom partition equals the actual pair of parameters. -/
theorem Exact.recover_bottom [Nonempty I] (stage : Exact π q (subsetAction Λ j) d ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (bot : Bottom π R) (x : Ω) {k N : ℕ}
    (hr : pairRank π R = k+1) (hd : classSize R x = N.choose k) :
    k = j ∧ N = Fintype.card Λ := by
  rw [bot.unique (stage.bottom trans lo hi)] at hr hd
  obtain ⟨a,b⟩ := subset_parameters_unique lo (by omega : j ≤ Fintype.card Λ)
    (stage.pairRank_fibers trans hi) (classSize_fibers d x) hr hd
  exact ⟨a.symm,b.symm⟩

end ThreePlane.Exchange.Wreath
