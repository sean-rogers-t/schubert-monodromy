module

public import ThreeGlobal.ExchangeNumberOrder
public import ThreeGlobal.ExchangeNumberCount

/-!
# The distribution of distances determines the tower

Sort the distinct values after removing the diagonal and read each
multiplicity once, in that order. This definition uses only a row of
the distance matrix.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

variable {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ} {S : Set G}

def distances [Finite Ω] (d : Ω → Ω → ℤ) (x : Ω) : List ℤ :=
  ((Set.finite_range (d x)).toFinset.erase (d x x)).sort (· ≤ ·)

def distribution [Finite Ω] (d : Ω → Ω → ℤ) (x : Ω) : List ℕ :=
  (distances d x).map fun r => Nat.card {y : Ω // d x y = r}

theorem distances_mem [Finite Ω] {x : Ω} {a : ℤ} :
    a ∈ distances d x ↔ a ≠ d x x ∧ ∃ y, d x y = a := by
  rw [distances,mem_sort,mem_erase,Set.Finite.mem_toFinset,Set.mem_range]

theorem distances_strict [Finite Ω] (d : Ω → Ω → ℤ) (x : Ω) : (distances d x).SortedLT :=
  sortedLT_sort _

theorem distribution_congr [Finite Ω] [Finite Ψ] (f : Ω ≃ Ψ)
    (h : ∀ a b, d a b = d' (f a) (f b)) (x : Ω) :
    distribution d x = distribution d' (f x) := by
  have eq : distances d x = distances d' (f x) := by
    refine (distances_strict _ _).eq_of_mem_iff (distances_strict _ _) (fun a => ?_)
    rw [distances_mem,distances_mem,h]
    exact and_congr_right fun _ => ⟨fun ⟨y,hy⟩ => ⟨f y,(h x y).symm.trans hy⟩,
      fun ⟨y,hy⟩ => ⟨f.symm y,by rw [h,f.apply_symm_apply,hy]⟩⟩
  rw [distribution,distribution,eq]
  exact List.map_congr_left fun _ _ =>
    Nat.card_congr (f.subtypeEquiv fun y => by rw [h])

theorem OrderedNumbers.eq (ord : OrderedNumbers π xs d z) (x y u v) :
    d x y = d u v ↔ z x y = z u v := by
  have a := ord.2 x y u v
  have := ord.2 u v x y
  omega

theorem Numbering.distances_eq [Finite Ω] (a : Numbering π xs z)
    (ord : OrderedNumbers π xs d z) (x : Ω) {f : ℕ → Ω}
    (hf : ∀ i < offDiagonal xs, z x (f i) = i+1) :
    distances d x = (List.range (offDiagonal xs)).map (fun i => d x (f i)) := by
  have sorted : ((List.range (offDiagonal xs)).map (fun i => d x (f i))).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt
    rw [ord.2,hf i (List.mem_range.mp hi),hf j (List.mem_range.mp hj)]
    exact Nat.succ_lt_succ lt
  apply (distances_strict _ _).eq_of_mem_iff sorted
  intro b
  rw [distances_mem,List.mem_map]
  constructor
  · rintro ⟨ne,y,rfl⟩
    have hp : z x y ≠ 0 := fun h => ne ((ord.eq _ _ _ _).mpr
      (h.trans ((a.zero x x).mpr rfl).symm))
    have h := a.bound x y
    have lt : z x y - 1 < offDiagonal xs := by omega
    refine ⟨_,List.mem_range.mpr lt,?_⟩
    rw [ord.eq,hf _ lt]
    omega
  rintro ⟨i,hi,rfl⟩
  refine ⟨?_,_,rfl⟩
  rw [Ne,ord.eq,hf _ (List.mem_range.mp hi),(a.zero x x).mpr rfl]
  omega

theorem Numbering.distribution [Finite Ω] (a : Numbering π xs z)
    (inv : PreservesDistance π d) (steps : Steps π d S z (offDiagonal xs)) (x : Ω) :
    Wreath.distribution d x = towerCounts xs := by
  obtain ⟨f,hf⟩ := a.row steps x
  have ord := a.ordered inv steps
  rw [Wreath.distribution,a.distances_eq ord x hf,List.map_map,← a.counts x]
  refine List.map_congr_left fun i hi => Nat.card_congr ?_
  refine Equiv.subtypeEquivRight fun y => ?_
  simp only [ord.eq,hf i (List.mem_range.mp hi)]

end ThreePlane.Exchange.Wreath
