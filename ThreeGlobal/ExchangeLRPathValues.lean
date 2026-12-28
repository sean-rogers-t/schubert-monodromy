module

public import ThreeGlobal.ExchangeLRPathSizes
public import Mathlib.Data.List.FinRange

/-!
# Two-row counts with arbitrary finite label types

The auxiliary list `values` need not specify an order. The final formula
uses `List.ofFn` in any order selected by the caller, including repeated
weights with distinct labels.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

theorem count_step (a b : ℕ) (t : List ℕ) :
    count ((a+1) :: (b+1) :: t) = count ((a+b+2) :: t) + count (a :: b :: t) := by
  rw [count_fusion, show min (a+1) (b+1) + 1 = min a b + 1 + 1 by omega,
    Finset.sum_range_succ', count_fusion a b, add_comm]
  congr 1
  · rw [show a+1+(b+1)-2*0 = a+b+2 by omega]
  apply Finset.sum_congr rfl
  intro i _
  rw [show a+1+(b+1)-2*(i+1) = a+b-2*i by omega]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def values (d : ι → ℕ) : List ℕ := Finset.univ.toList.map d

theorem sum_values (d : ι → ℕ) : (values d).sum = ∑ i, d i :=
  Finset.sum_map_toList _ _

theorem mem_values {d : ι → ℕ} {x : ℕ} : x ∈ values d ↔ ∃ i, d i = x := by
  simp [values]

theorem forall_values {d : ι → ℕ} {p : ℕ → Prop} :
    (∀ x ∈ values d, p x) ↔ ∀ i, p (d i) := by
  constructor
  · exact fun h i => h _ (mem_values.mpr ⟨i,rfl⟩)
  intro h x hx
  obtain ⟨i,rfl⟩ := mem_values.mp hx
  exact h i

theorem length_values_pos (d : ι → ℕ) :
    ((values d).filter (0 < ·)).length = (Finset.univ.filter fun i => 0 < d i).card := by
  rw [values, List.filter_map, List.length_map, ← Finset.length_toList]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    (Finset.nodup_toList _)).mpr
  simp

private theorem values_list (d : ι → ℕ) {l : List ι} (hl : l.Nodup)
    (mem : ∀ i, i ∈ l) : (values d).Perm (l.map d) :=
  ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).mpr
    (fun i => iff_of_true (by simp) (mem i))).map d

theorem values_equiv {d : ι → ℕ} {c : κ → ℕ} (e : ι ≃ κ)
    (h : ∀ i, c (e i) = d i) : (values c).Perm (values d) := by
  have g := values_list c ((Finset.nodup_toList Finset.univ).map e.injective)
    (fun i => by obtain ⟨j,rfl⟩ := e.surjective i; simp)
  rwa [List.map_map, show c ∘ e = d from funext h] at g

theorem values_ofFn {t : ℕ} (d : ι → ℕ) (e : Fin t ≃ ι) :
    (values d).Perm (List.ofFn fun i => d (e i)) := by
  have g := values_list d (List.nodup_ofFn.mpr e.injective)
    (fun i => List.mem_ofFn.mpr (e.surjective i))
  rwa [List.map_ofFn] at g

theorem values_option (d : Option ι → ℕ) :
    (values d).Perm (d none :: values fun i => d (some i)) := by
  have h : (none :: (Finset.univ : Finset ι).toList.map some).Nodup :=
    List.nodup_cons.mpr ⟨by simp, (Finset.nodup_toList _).map (Option.some_injective _)⟩
  have g := values_list d h (fun i => by cases i <;> simp)
  rwa [List.map_cons, List.map_map] at g

/-- Among four active labels, at least one of two disjoint pairs fits. -/
theorem light_pair {m : ℕ} {d : ι → ℕ} (ar : ∑ i, d i = 2*m)
    (many : 4 ≤ (Finset.univ.filter fun i => 0 < d i).card) :
    ∃ u v, u ≠ v ∧ 0 < d u ∧ 0 < d v ∧ d u + d v ≤ m := by
  classical
  obtain ⟨x,y,z,w,hx,hy,hz,hw,xy,xz,xw,yz,yw,zw⟩ := Finset.three_lt_card_iff.mp many
  have bound := Finset.sum_le_sum_of_subset (f := d) (Finset.subset_univ {x,y,z,w})
  rw [ar] at bound
  simp [xy,xz,xw,yz,yw,zw] at bound
  by_cases h : d x + d y ≤ m
  · exact ⟨x,y,xy,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,h⟩
  exact ⟨z,w,zw,(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hw).2,by omega⟩

end ThreePlane.Compute.LR
