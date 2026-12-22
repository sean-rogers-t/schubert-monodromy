module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

noncomputable section
namespace Schubert.Cyclic


/-- Number slots consecutively inside each block, then take the ordered
pair (round, residue). For any fixed residue there is exactly one slot
in each round, and these slots lie in distinct blocks. -/
def slots {s k m : ℕ} (a : Fin s → ℕ) (total : ∑ i, a i = k * m) :
    ((i : Fin s) × Fin (a i)) ≃ Fin k × Fin m :=
  finSigmaFinEquiv.trans ((finCongr total).trans finProdFinEquiv.symm)

theorem slots_color {s k m : ℕ} (a : Fin s → ℕ) (total : ∑ i, a i = k * m)
    (i : Fin s) (j : Fin (a i)) :
    ((slots a total ⟨i,j⟩).2 : ℕ) =
      ((∑ r : Fin i, a (Fin.castLE i.isLt.le r)) + j) % m := by
  change (finSigmaFinEquiv (n := a) ⟨i,j⟩ : ℕ) % m = _
  rw [finSigmaFinEquiv_apply]

theorem slots_injective {s k m : ℕ} (a : Fin s → ℕ) (cap : ∀ i, a i ≤ m)
    (total : ∑ i, a i = k * m) (i : Fin s) :
    Function.Injective (fun j : Fin (a i) ↦ (slots a total ⟨i,j⟩).2) := by
  intro j l eq
  have e := congrArg Fin.val eq
  change ((slots a total ⟨i,j⟩).2 : ℕ) = ((slots a total ⟨i,l⟩).2 : ℕ) at e
  rw [slots_color, slots_color] at e
  have le : ∀ x y : Fin (a i), ∀ t : ℕ, (t + x.val) % m = (t + y.val) % m → x.val ≤ y.val := by
    intro x y t h
    have hz := Nat.sub_mod_eq_zero_of_mod_eq h
    have := cap i
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  exact Fin.ext (Nat.le_antisymm (le _ _ _ e) (le _ _ _ e.symm))

/-- Reindex the ordered blocks and the residue labels by arbitrary
finite types, retaining the bijection of the entire set of slots. -/
theorem assignment (β : Type*) [Fintype β] {ι : Type*} [Fintype ι]
    {k : ℕ} (a : ι → ℕ) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = k * Fintype.card β) :
    ∃ E : ((i : ι) × Fin (a i)) ≃ Fin k × β,
      ∀ i, Function.Injective (fun j : Fin (a i) ↦ (E ⟨i,j⟩).2) := by
  let u := (Fintype.equivFin ι).symm
  let v := (Fintype.equivFin β).symm
  let U := Equiv.sigmaCongrLeft (β := fun i => Fin (a i)) u
  have ht : (∑ j, a (u j)) = k * Fintype.card β := (u.sum_comp a).trans total
  let e := slots (fun j => a (u j)) ht
  let E := U.symm.trans (e.trans ((Equiv.refl _).prodCongr v))
  refine ⟨E, ?_⟩
  intro i
  obtain ⟨r,rfl⟩ := u.surjective i
  intro x y h
  change (E (U ⟨r,x⟩)).2 = (E (U ⟨r,y⟩)).2 at h
  simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply] at h
  exact slots_injective _ (fun j => cap (u j)) ht r (v.injective h)

/-- The $k$ blocks containing a given color are indexed by rounds.
Both the distinctness and the exhaustion are part of the equivalence. -/
theorem balanced (β : Type*) [Fintype β] {ι : Type*} [Fintype ι]
    {k : ℕ} (a : ι → ℕ) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = k * Fintype.card β) :
    ∃ color : ∀ i, Fin (a i) ↪ β, ∀ b : β,
      Nonempty (Fin k ≃ { i : ι // b ∈ Set.range (color i) }) := by
  obtain ⟨E, inj⟩ := assignment β a cap total
  let color : ∀ i, Fin (a i) ↪ β := fun i => ⟨_,inj i⟩
  refine ⟨color, ?_⟩
  intro b
  have mem (r : Fin k) : b ∈ Set.range (color (E.symm (r,b)).1) :=
    ⟨(E.symm (r,b)).2, congrArg Prod.snd (E.apply_symm_apply (r,b))⟩
  let pick : Fin k → { i : ι // b ∈ Set.range (color i) } :=
    fun r => ⟨_,mem r⟩
  have uniq (x y : (i : ι) × Fin (a i)) (he : x.1 = y.1)
      (hc : (E x).2 = (E y).2) : x = y := by
    obtain ⟨i,j⟩ := x
    obtain ⟨l,t⟩ := y
    change i = l at he
    subst l
    exact congrArg (Sigma.mk i) (inj i hc)
  refine ⟨Equiv.ofBijective pick ⟨?_,?_⟩⟩
  · intro r t he
    have eq : E.symm (r,b) = E.symm (t,b) :=
      uniq _ _ (congrArg Subtype.val he) (by simp)
    exact congrArg Prod.fst (E.symm.injective eq)
  · rintro ⟨i,j,hj⟩
    change (E ⟨i,j⟩).2 = b at hj
    refine ⟨(E ⟨i,j⟩).1, Subtype.ext ?_⟩
    change (E.symm ((E ⟨i,j⟩).1, b)).1 = i
    rw [← hj, Prod.mk.eta, E.symm_apply_apply]

/-- Choose marks on the affine rational normal curve. Every $k$ of
them detect every nonzero linear functional in dimension $k$. -/
theorem general_position (K α ι : Type*) [Field K] [Infinite K]
    [Fintype α] [Fintype ι] (hk : 0 < Fintype.card α) :
    ∃ v : ι → α → K, (∀ i, v i ≠ 0) ∧
      ∀ p : Fin (Fintype.card α) ↪ ι, ∀ w : α → K,
        (∀ r, w ⬝ᵥ v (p r) = 0) → w = 0 := by
  let k := Fintype.card α
  let u := Fintype.equivFin α
  let t : ι ↪ K := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  let v : ι → α → K := fun i c => (t i) ^ (u c).val
  refine ⟨v,?_,?_⟩
  · intro i hz
    have h := congrFun hz (u.symm ⟨0,hk⟩)
    simp [v] at h
  · intro p w hw
    have vanish : (fun j : Fin k => w (u.symm j)) = 0 := by
      apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (t.injective.comp p.injective)
      intro r
      have h := hw r
      rw [dotProduct, ← u.symm.sum_comp] at h
      simpa only [v, Function.comp_apply, Equiv.apply_symm_apply] using h
    funext c
    simpa using congrFun vanish (u c)

/-- A simultaneous choice of cyclic colors and nonzero marks such
that the marks meeting any given color span the solution space. -/
theorem exists_marks (K α β : Type*) [Field K] [Infinite K]
    [Fintype α] [Fintype β] {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) (_hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    ∃ (color : ∀ i, Fin (a i) ↪ β) (v : ι → α → K), (∀ i, v i ≠ 0) ∧
      ∀ b : β, ∀ w : α → K, (∀ i, b ∈ Set.range (color i) → w ⬝ᵥ v i = 0) → w = 0 := by
  obtain ⟨color,hbal⟩ := balanced β a cap total
  obtain ⟨v,hn,hg⟩ := general_position K α ι hk
  refine ⟨color,v,hn,?_⟩
  intro b w hw
  obtain ⟨e⟩ := hbal b
  let p : Fin (Fintype.card α) ↪ ι := ⟨fun r => (e r).1,
    fun _ _ he => e.injective (Subtype.ext he)⟩
  exact hg p w (fun r => hw _ (e r).2)

end Schubert.Cyclic
