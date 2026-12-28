import ThreeGlobal.ExchangeResolventAction

/-! Removing an empty condition preserves the permutation action.
This bounds the number of flags in the inverse problem on any rectangle. -/

namespace RectangleSearch

open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Exchange.Realize
open ThreePlane.Exchange.Simplify ThreePlane.Exchange.Algorithm.Extension ThreePlane.Compute

variable {k m n : ℕ}

theorem add_empty (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → Fin k → ℕ} {b : κ → Fin k → ℕ}
    (s : Shape a n m) (s' : Shape b n m) (e : ι → κ) (inj : Function.Injective e)
    (same : ∀ i, b (e i) = a i) (extra : ∀ j ∉ Set.range e, ∀ r, b j r = 0) :
    ∃ f, SameAction (geometricAction K n m a) (geometricAction K n m b) f := by
  obtain ⟨L,_,_,_,y,hy⟩ := independent_constants K (Realize.Entry κ (Fin n) n)
  let p : Realize.Entry ι (Fin n) n → Realize.Entry κ (Fin n) n := Prod.map e id
  have ip : Function.Injective p := inj.prodMap Function.injective_id
  obtain ⟨g,u,fg,lift,descend⟩ := subarray_action s ip hy
  obtain ⟨h,v,ah⟩ := array_action s' hy
  have flags (i : ι) (j : Fin k) : steps g a m i j = steps h b m (e i) j := by
    have le : prescribedPivots m (a i) j ≤ n := by
      have := s.size
      unfold prescribedPivots
      omega
    rw [steps,steps,same,fg _ _ le,ah.flags _ _ le]
    rfl
  have sameSol (H : Submodule L (Fin n → L)) :
      H ∈ solutions g a m ↔ H ∈ solutions h b m := by
    constructor
    · rintro ⟨dim,hg⟩
      refine ⟨dim,fun i j => ?_⟩
      by_cases hi : i ∈ Set.range e
      · obtain ⟨t,rfl⟩ := hi
        rw [← flags t j]
        exact hg t j
      exact Opposite.empty_step h s'.size dim i j (extra i hi j)
    rintro ⟨dim,hh⟩
    exact ⟨dim,fun i j => by rw [flags]; exact hh (e i) j⟩
  let c : ↥(solutions g a m) ≃ ↥(solutions h b m) := Equiv.subtypeEquivRight sameSol
  let f := (u.trans c).trans v.symm
  have cf (P) : (v (f P)).val = (u P).val := by
    change (v (v.symm (c (u P)))).val = _
    rw [v.apply_symm_apply]
    rfl
  refine ⟨f,?_,?_⟩
  · intro σ
    obtain ⟨τ,fix,act⟩ := lift σ
    obtain ⟨ρ,move⟩ := ah.descend τ fix
    refine ⟨ρ,fun P => v.injective (Subtype.ext ?_)⟩
    rw [cf,act,move,cf]
  intro ρ
  obtain ⟨τ,fix,act⟩ := ah.lift ρ
  obtain ⟨σ,move⟩ := descend τ fix
  refine ⟨σ,fun P => v.injective (Subtype.ext ?_)⟩
  rw [cf,move,act,cf]

private theorem zero_row {p : List ℕ} (h : p.sum = 0) (i : ℕ) : p[i]?.getD 0 = 0 := by
  induction p generalizing i with
  | nil => simp
  | cons x t ih =>
    rw [List.sum_cons] at h
    cases i with
    | zero => exact (show x = 0 by omega)
    | succ i => simpa using ih (by omega) i

theorem drop_empty {l : Partitions} {p : List ℕ} (v : ValidInput k m (p :: l))
    (zero : p.sum = 0) :
    Compute.classify k m l = Compute.classify k m (p :: l) := by
  have v' : ValidInput k m l :=
    ⟨fun z hz => v.1 z (List.mem_cons_of_mem _ hz),by simpa [zero] using v.2⟩
  have e : ∀ i : Fin l.length, rows k (p :: l) i.succ = rows k l i := fun _ => rfl
  have extra : ∀ i : Fin (l.length+1), i ∉ Set.range Fin.succ →
      ∀ j, rows k (p :: l) i j = 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ j => zero_row zero j.val
    | succ i => exact fun h => (h ⟨i,rfl⟩).elim
  have s := ((validInput_iff ..).mp v').2
  have t := ((validInput_iff ..).mp v).2
  obtain ⟨_,same⟩ := add_empty (AlgebraicClosure ℚ) s t Fin.succ (Fin.succ_injective _) e extra
  rw [classify_valid v',classify_valid v]
  exact congrArg answer (compute_congr s t same)

private theorem area_bound {l : Partitions} (nonzero : ∀ p ∈ l, p.sum ≠ 0) :
    l.length ≤ (l.map List.sum).sum := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    have hp := ih (fun z hz => nonzero z (List.mem_cons_of_mem _ hz))
    have := nonzero p List.mem_cons_self
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem bound {d : ℕ} {xs : Levels} {l : Partitions}
    (h : Compute.classify k m l = .positive d xs) :
    ∃ u : Partitions, u.length ≤ k*m ∧ Compute.classify k m u = .positive d xs := by
  classical
  let P := fun r => ∃ u : Partitions, u.length = r ∧ Compute.classify k m u = .positive d xs
  have ex : ∃ r, P r := ⟨_,l,rfl,h⟩
  obtain ⟨u,len,ans⟩ := Nat.find_spec ex
  have v := ((classify_positive ℚ ..).mp ans).1
  refine ⟨u,?_,ans⟩
  rw [← v.2]
  apply area_bound
  intro p hp z
  have perm := List.perm_cons_erase hp
  have short := (drop_empty (valid_perm perm v) z).trans (positive_perm perm ans)
  have low := Nat.find_min' ex (show P (u.erase p).length from ⟨_,rfl,short⟩)
  have eq := perm.length_eq
  rw [List.length_cons] at eq
  omega

#print axioms add_empty
#print axioms drop_empty
#print axioms bound
end RectangleSearch
