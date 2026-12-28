module

public import ThreeGlobal.ExchangeSimplifyArray

/-!
# Quotient coordinates for a line shared by many flag steps

Let the chosen steps have codimensions summing to n in dimension n+1.
Normalize a common vector at a nonzero coordinate. In each expression
for this vector choose *any* column with nonzero coefficient and record
the projections of the other columns, the lost coordinates, the direction
of the line, and all expression coefficients. These data recover every
entry of the original arrays. Their number is exactly right, so the new
coordinates are independent too. In particular none of the coefficients
can vanish, and we may subsequently choose the final column of each step.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify.Common

open ThreePlane.Frame ThreePlane.Cover Realize Realize.Spread

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

abbrev Slots (p : ι → Fin (n+1)) (i : ι) := Fin ((p i).val + 1)

abbrev Coeff (L : Type) (p : ι → Fin (n+1)) := ∀ i, Slots p i → L

abbrev Indices (p : ι → Fin (n+1)) :=
  Entry ι (Fin n) n ⊕ (ι × Fin n) ⊕ Fin n ⊕ (Σ i, Slots p i)

def Total [Fintype ι] (p : ι → Fin (n+1)) : Prop := ∑ i, (n - (p i).val) = n

variable {p : ι → Fin (n+1)} {x : Short L ι (n+1) (n+1)} {w : Fin (n+1) → L}
  {c : Coeff L p} {b : ∀ i, Slots p i} {a : Fin (n+1)}

theorem indices_card [Fintype ι] (tot : Total p) :
    Nat.card (Indices p) = Nat.card (Entry ι (Fin (n+1)) (n+1)) := by
  have eq : n + ∑ i, ((p i).val + 1) = Fintype.card ι * (n+1) := by
    calc
      _ = ∑ i, (n - (p i).val + ((p i).val + 1)) := by
        conv_rhs => rw [Finset.sum_add_distrib,show ∑ i, (n - (p i).val) = n from tot]
      _ = ∑ _i : ι, (n+1) := Finset.sum_congr rfl fun i _ => by omega
      _ = _ := by simp
  simp only [Indices,Entry,Slots,Nat.card_eq_fintype_card,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,eq]
  ring

abbrev idx (p : ι → Fin (n+1)) (i : ι) (j : Slots p i) : Fin (n+1) :=
  Fin.castLE (p i).isLt j

def Represents (x : Short L ι (n+1) (n+1)) (w : Fin (n+1) → L) (c : Coeff L p) : Prop :=
  ∀ i r, ∑ j, x (i,idx p i j,r) * c i j = w r

def keep (b : ∀ i, Slots p i) (i : ι) (j : Fin n) : Fin (n+1) :=
  (idx p i (b i)).succAbove j

def record (x : Short L ι (n+1) (n+1)) (w : Fin (n+1) → L) (c : Coeff L p)
    (a : Fin (n+1)) (b : ∀ i, Slots p i) : Indices p → L :=
  Sum.elim (fun ⟨i,j,r⟩ =>
    x (i,keep b i j,a.succAbove r) - x (i,keep b i j,a) * w (a.succAbove r))
    (Sum.elim (fun ⟨i,j⟩ => x (i,keep b i j,a))
      (Sum.elim (fun r => w (a.succAbove r)) (fun ⟨i,j⟩ => c i j)))

theorem recover (K : Type) [Field K] [Algebra K L] (rep : Represents x w c)
    (one : w a = 1) (nz : ∀ i, c i (b i) ≠ 0) (t) :
    x t ∈ IntermediateField.adjoin K (Set.range (record x w c a b)) := by
  let F := IntermediateField.adjoin K (Set.range (record x w c a b))
  have mem (j) : record x w c a b j ∈ F :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  have mw (r) : w r ∈ F := by
    by_cases e : r = a
    · rw [e,one]; exact F.one_mem
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq e
    exact mem (.inr (.inr (.inl u)))
  have mc (i j) : c i j ∈ F := mem (.inr (.inr (.inr ⟨i,j⟩)))
  have other (i j r) (ne : j ≠ idx p i (b i)) : x (i,j,r) ∈ F := by
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq ne
    have h : x (i,keep b i s,a) ∈ F := mem (.inr (.inl (i,s)))
    by_cases e : r = a
    · rw [e]; exact h
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq e
    change x (i,keep b i s,a.succAbove u) ∈ F
    have v : x (i,keep b i s,a.succAbove u) - x (i,keep b i s,a) * w (a.succAbove u) ∈ F :=
      mem (.inl (i,s,u))
    simpa only [sub_add_cancel] using F.add_mem v (F.mul_mem h (mw (a.succAbove u)))
  obtain ⟨i,j,r⟩ := t
  change x (i,j,r) ∈ F
  by_cases ne : j ≠ idx p i (b i)
  · exact other i j r ne
  rw [not_ne_iff.mp ne]
  let u (s : Slots p i) := x (i,idx p i s,r) * c i s
  have sum : ∑ s ∈ Finset.univ.erase (b i), u s ∈ F := by
    apply F.sum_mem
    intro s hs
    exact F.mul_mem (other _ _ _ ((Fin.castLE_injective (p i).isLt).ne
      (Finset.mem_erase.mp hs).1)) (mc ..)
  have eq := (Finset.add_sum_erase Finset.univ u (Finset.mem_univ (b i))).trans (rep i r)
  have prod : u (b i) ∈ F := (eq_sub_of_add_eq eq).symm ▸ F.sub_mem (mw r) sum
  simpa only [u,mul_div_cancel_right₀ _ (nz i)] using F.div_mem prod (mc i (b i))

theorem record_free [Fintype ι] (free : AlgebraicIndependent K x) (tot : Total p)
    (rep : Represents x w c) (one : w a = 1) (nz : ∀ i, c i (b i) ≠ 0) :
    AlgebraicIndependent K (record x w c a b) := by
  let F := IntermediateField.adjoin K (Set.range (record x w c a b))
  let y : Entry ι (Fin (n+1)) (n+1) → F := fun t => ⟨x t,recover K rep one nz t⟩
  have hy : AlgebraicIndependent K y := AlgebraicIndependent.of_comp F.val free
  apply entries_independent_of_full_trdeg
  rw [indices_card tot]
  have ht := Cardinal.toNat_le_toNat hy.lift_cardinalMk_le_trdeg
    (Cardinal.lift_lt_aleph0.mpr (entries_trdeg_finite K (record x w c a b)))
  simpa only [Cardinal.toNat_lift,Cardinal.toNat_mk] using ht

end ThreePlane.Exchange.Simplify.Common
