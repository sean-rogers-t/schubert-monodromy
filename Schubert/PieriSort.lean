module

public import Schubert.PieriBase

@[expose] public section

/-! # Sorting unordered columns into a Pieri path

At each cut sort the column heights in decreasing order. The resulting
path still has horizontal steps, since order statistics preserve both
inequalities bounding an increment. The multiplicities of all heights
at each cut are retained.
-/

noncomputable section
namespace Schubert.Pieri
open Finset Cyclic

variable {n k m : ℕ} {a : Fin n → ℕ}

def sorted (h : Fin m → ℕ) := h ∘ (Tuple.sortDesc h)

theorem sorted_sum (h : Fin m → ℕ) (f : ℕ → ℕ) :
    (∑ b, f (sorted h b)) = ∑ b, f (h b) :=
  Equiv.sum_comp (Tuple.sortDesc h) (f ∘ h)

theorem threshold (h : Fin m → ℕ) (b : Fin m) (r : ℕ) :
    b.val < (univ.filter fun i => r ≤ h i).card ↔ r ≤ sorted h b := by
  unfold sorted
  rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc h)]
  rw [card_filter,card_filter]
  exact (congrArg (b.val < ·) (sorted_sum h (fun x => if r ≤ x then 1 else 0)).symm).to_iff

theorem sorted_le {f g : Fin m → ℕ} {d : ℕ} (h : ∀ i, f i ≤ g i + d)
    (b : Fin m) : sorted f b ≤ sorted g b + d := by
  have sub : (univ.filter fun i => sorted f b ≤ f i) ⊆
      (univ.filter fun i => sorted f b - d ≤ g i) := by
    intro i hi
    have := (mem_filter.mp hi).2.trans (h i)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have lt := lt_of_lt_of_le ((threshold f b _).mpr le_rfl) (card_le_card sub)
  have := (threshold g b _).mp lt
  omega

/-- A collection of columns with no prescribed order. -/
structure Columns (k m : ℕ) (a : Fin n → ℕ) where
  sets : Fin m → Finset (Fin n)
  size : ∀ b, (sets b).card = k
  content : ∀ i, (∑ b, if i ∈ sets b then 1 else 0) = a i

namespace Columns

def fromColor (color : ∀ i, Fin (a i) ↪ Fin m)
    (bal : ∀ b : Fin m, Nonempty (Fin k ≃ {i : Fin n // b ∈ Set.range (color i)})) :
    Columns k m a where
  sets := row color
  size := row_card color bal
  content i := by
    rw [← card_filter]
    have eq : (univ.filter fun b => i ∈ row color b) = univ.image (color i) := by
      ext b
      simp [Set.mem_range]
    rw [eq,card_image_of_injective _ (color i).injective,card_univ,Fintype.card_fin]

def profile (C : Columns k m a) (t : Fin (n+1)) (b : Fin m) := cut (C.sets b) t

def path (C : Columns k m a) : Path k m a where
  height t := sorted (C.profile t)
  bound t c := (card_filter_le _ _).trans_eq (C.size _)
  empty c := cut_zero _
  full c := (cut_last _).trans (C.size _)
  partition t := Tuple.antitone_sortDesc _
  step i c := by
    have h (b) : C.profile i.succ b =
        C.profile i.castSucc b + if i ∈ C.sets b then 1 else 0 := cut_succ _ _
    exact ⟨sorted_le (f:=C.profile i.castSucc) (g:=C.profile i.succ) (d:=0) (fun b => by have := h b; omega) c,
      sorted_le (f:=C.profile i.succ) (g:=C.profile i.castSucc) (d:=1) (fun b => by rw [h]; split <;> omega) c⟩
  size i := by
    have eq (t : Fin (n+1)) : (∑ b, sorted (C.profile t) b) = ∑ b, C.profile t b :=
      sorted_sum _ id
    rw [eq,eq,← C.content,← sum_add_distrib]
    exact sum_congr rfl (fun b _ => cut_succ _ _)

theorem exists_path (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    Nonempty (Path k m a) := by
  obtain ⟨c,h⟩ := balanced (Fin m) (k:=k) a (by simpa using cap) (by simpa using total)
  exact ⟨(fromColor c h).path⟩

end Columns
end Schubert.Pieri
