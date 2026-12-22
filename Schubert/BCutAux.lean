module

public import Schubert.BCutFrames

@[expose] public section

/-! # Auxiliary Plücker and input hyperplane sections

The Plücker cut appends one fixed frame. An input cut restricts one
matrix to a codimension-one subspace of its column domain. All such
restricted matrices can still be chosen independently.
-/

noncomputable section
namespace Schubert.BCut
open PenFlag Intrinsic Module FrameMap LinearMap MvPolynomial
open scoped Classical

variable {α β ι J : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype J] {a b : ι → ℕ}

omit [Fintype α] [Fintype β] in
theorem reduced_sum (pos : ∀ j, 0 < a j) (i : ι) :
    (∑ j, reduced a i j) + 1 = ∑ j, a j := by
  have e (j : ι) : a j = reduced a i j + if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp [reduced,Nat.sub_add_cancel (pos i)]
    · simp [reduced,h]
  calc
    _ = ∑ j, (reduced a i j + if j = i then 1 else 0) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun j _ => (e j).symm)

omit [Fintype α] [Fintype β] in
theorem raise_sum (b : ι → ℕ) (j : ι) : (∑ l, raiseAt b j l) = (∑ l, b l) + 1 := by
  have e (l : ι) : raiseAt b j l = b l + if l = j then 1 else 0 := by
    by_cases h : l = j <;> simp [raiseAt,h]
  simp [e,Finset.sum_add_distrib]

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ j, b j ≤ Fintype.card β)
    (total : (∑ j, b j) + 1 = Fintype.card α * Fintype.card β)
    (L : (J → ℂ) →ₗ[ℂ] Matrices α β b) (sur : Function.Surjective L)

include hk hm cap total sur in
theorem plucker_open :
    ∃ p : MvPolynomial J ℂ, p ≠ 0 ∧ ∀ y, aeval y p ≠ 0 →
      ∃ T, Counted (add b) (insert (fun j => range (L y j)) T) := by
  have bound : ∀ j, add b j ≤ Fintype.card β := by
    rintro (_ | j)
    · exact hm
    · exact cap j
  have num : ∑ j, add b j = Fintype.card α * Fintype.card β := by
    rw [Fintype.sum_option,add_comm]
    exact total
  obtain ⟨M,good⟩ := counted_at (J:=J) hk hm bound num
  let A : (J → ℂ) →ₗ[ℂ] Matrices α β (add b) :=
    { toFun x j := match j with
        | none => 0
        | some l => L x l
      map_add' := by
        intro x y
        funext j
        cases j <;> simp [map_add]
        rfl
      map_smul' := by
        intro s x
        funext j
        cases j <;> simp [map_smul]
        rfl }
  let c : Matrices α β (add b) := fun j => match j with
    | none => M none
    | some _ => 0
  have e (y) (j) : range ((A y + c) j) =
      insert (fun l => range (L y l)) (range (M none)) j := by
    cases j with
    | none => simp [A,c,insert]
    | some l =>
      change range (L y l + 0) = range (L y l)
      rw [add_zero]
  obtain ⟨x,hx⟩ := sur (fun j => M (some j))
  obtain ⟨p,np,ok⟩ := good A c x (by
    funext j
    cases j <;> simp [A,c,hx])
  refine ⟨p,np,fun y hy => ⟨range (M none),?_⟩⟩
  rw [← funext (e y)]
  exact ok y hy

private theorem restrict_onto {U V Z : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Z] [Module ℂ U] [Module ℂ V] [Module ℂ Z]
    (f : U →ₗ[ℂ] V) (hf : Function.Injective f) (M : U →ₗ[ℂ] Z) :
    ∃ N : V →ₗ[ℂ] Z, N.comp f = M := by
  obtain ⟨s,hs⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  exact ⟨M.comp s,by rw [comp_assoc,hs,comp_id]⟩

include hk hm cap total sur in
theorem hyper_open (j : ι) (hj : b j < Fintype.card β) :
    ∃ p : MvPolynomial J ℂ, p ≠ 0 ∧ ∀ y, aeval y p ≠ 0 →
      ∃ T, T ≤ range (L y j) ∧
        Counted (raiseAt b j) (Function.update (fun l => range (L y l)) j T) := by
  let c := raiseAt b j
  have bound (l) : c l ≤ Fintype.card β := by
    by_cases h : l = j
    · subst l
      simpa [c,raiseAt] using hj
    · simpa [c,raiseAt,h] using cap l
  have num : ∑ l, c l = Fintype.card α * Fintype.card β :=
    (raise_sum b j).trans total
  let D (n : ℕ) := ℂ × (Fin (Fintype.card β - n) → ℂ)
  have dim (n : ℕ) : finrank ℂ (D n) = 1 + (Fintype.card β - n) := by
    unfold D
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
  have small (l) : finrank ℂ (D (c l)) ≤ finrank ℂ (D (b l)) := by
    rw [dim,dim]
    unfold c raiseAt
    split <;> omega
  choose f hf using fun l => finrank_le_iff_exists_linearMap.mp (small l)
  have onto (l) (h : l ≠ j) : Function.Surjective (f l) := by
    apply (injective_iff_surjective_of_finrank_eq_finrank ?_).mp (hf l)
    rw [dim,dim]
    simp [c,raiseAt,h]
  let A : (J → ℂ) →ₗ[ℂ] Matrices α β c :=
    { toFun x l := (L x l).comp (f l)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  obtain ⟨M,good⟩ := counted_at (J:=J) hk hm bound num
  choose N hN using fun l => restrict_onto (f l) (hf l) (M l)
  obtain ⟨x,hx⟩ := sur N
  obtain ⟨p,np,ok⟩ := good A 0 x (by
    rw [add_zero]
    funext l
    change (L x l).comp (f l) = M l
    rw [hx,hN])
  refine ⟨p,np,fun y hy => ⟨range (A y j),range_comp_le_range _ _,?_⟩⟩
  have eq : Function.update (fun l => range (L y l)) j (range (A y j)) =
      fun l => range ((A y + 0) l) := by
    rw [add_zero]
    funext l
    by_cases h : l = j
    · subst l
      rw [Function.update_self]
    · rw [Function.update_of_ne h]
      exact (range_comp_of_range_eq_top _ (range_eq_top.mpr (onto l h))).symm
  rw [eq]
  exact ok y hy

section

variable (pos : ∀ j, 0 < a j) (ha : ∀ j, a j ≤ Fintype.card β)
    (size : ∑ j, a j = Fintype.card α * Fintype.card β)

include hk hm pos ha size in
/-- One polynomial suffices for all auxiliary enumerations. -/
theorem aux_open (i : ι) :
    ∃ R : MvPolynomial (Coeff α β a) ℂ, R ≠ 0 ∧
      ∀ (x v : TgtIdx α β a → ℂ) (h : Adapted i x v), aeval (Sum.elim x v) R ≠ 0 →
        let U := W (flagOf i x v h)
        (∃ T, Counted (add (reduced a i)) (insert U T)) ∧
        ∀ j, reduced a i j < Fintype.card β →
          ∃ T, T ≤ U j ∧ Counted (raiseAt (reduced a i) j) (Function.update U j T) := by
  obtain ⟨A,onto,eq⟩ := read_reduced (α:=α) pos ha i
  have bounds (j) : reduced a i j ≤ Fintype.card β := by
    have := ha j
    unfold reduced
    split <;> omega
  have num := (reduced_sum pos i).trans size
  obtain ⟨p,np,pl⟩ := plucker_open hk hm bounds num A onto
  let I := {j // reduced a i j < Fintype.card β}
  choose q nq hp using fun j : I => hyper_open hk hm bounds num A onto j.val j.property
  refine ⟨p * ∏ j, q j,mul_ne_zero np (Finset.prod_ne_zero_iff.mpr fun j _ => nq j),?_⟩
  intro x v h hn
  rw [map_mul,map_prod] at hn
  dsimp only
  rw [← funext (eq x v h)]
  refine ⟨pl _ (left_ne_zero_of_mul hn),fun j hj => ?_⟩
  exact hp ⟨j,hj⟩ _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) _ (Finset.mem_univ _))

end

end Schubert.BCut
