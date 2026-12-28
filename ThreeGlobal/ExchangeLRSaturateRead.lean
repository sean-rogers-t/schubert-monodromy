module

public import ThreeGlobal.ProfileEulerFacts
public import ThreeGlobal.ExchangeLRTangentDim

/-! Invert a saturated sequence of flag ranks using its first hitting positions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

structure Walk (h : Fin (n+1) → ℕ) (k : ℕ) : Prop where
  start : h 0 = 0
  stop : h (Fin.last n) = k
  mono : Monotone h
  step : ∀ j : Fin n, h j.succ ≤ h j.castSucc + 1

def hit (h : Fin (n+1) → ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun t => h t ≤ i.val).card

def read (m : ℕ) (h : Fin (n+1) → ℕ) (i : Fin k) : ℕ :=
  m + (i.val+1) - hit h i

variable {h : Fin (n+1) → ℕ}

theorem Walk.iff (u : Walk h k) (i : Fin k) (t : Fin (n+1)) :
    hit h i ≤ t.val ↔ i.val < h t := by
  constructor
  · intro e
    by_contra! ne
    have le : Finset.Iic t ⊆ Finset.univ.filter fun j => h j ≤ i.val :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(u.mono (Finset.mem_Iic.mp hj)).trans ne⟩
    have c := Finset.card_le_card le
    rw [Fin.card_Iic] at c
    exact (Nat.not_succ_le_self _) (c.trans e)
  intro e
  have le : (Finset.univ.filter fun j => h j ≤ i.val) ⊆ Finset.Iio t := by
    intro j hj
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun ht =>
      (not_lt_of_ge ((u.mono ht).trans (Finset.mem_filter.mp hj).2)) e)
  exact (Finset.card_le_card le).trans_eq (Fin.card_Iio t)

def Walk.index (u : Walk h k) (i : Fin k) : Fin (n+1) :=
  ⟨hit h i,Nat.lt_succ_of_le ((u.iff i (Fin.last n)).mpr (by rw [u.stop]; exact i.isLt))⟩

theorem Walk.at_index (u : Walk h k) (i : Fin k) : h (u.index i) = i.val+1 := by
  have lt := (u.iff i (u.index i)).mp le_rfl
  generalize e : u.index i = t at *
  cases t using Fin.cases with
  | zero => rw [u.start] at lt; omega
  | succ j =>
    have b : ¬ hit h i ≤ j.castSucc.val := by
      change ¬ (u.index i).val ≤ _
      rw [e,Fin.val_succ,Fin.val_castSucc]
      omega
    have := not_lt.mp (mt (u.iff i j.castSucc).mpr b)
    have := u.step j
    omega

theorem Walk.strict (u : Walk h k) : StrictMono u.index := by
  intro i j e
  exact lt_of_not_ge fun g => by
    have a := u.mono g
    rw [u.at_index,u.at_index] at a
    omega

theorem Walk.bound (u : Walk h k) (t : Fin (n+1)) : h t ≤ t.val := by
  induction t using Fin.induction with
  | zero => rw [u.start]; exact le_rfl
  | succ j ih =>
    exact (u.step j).trans (Nat.succ_le_succ ih)

theorem Walk.box (u : Walk h k) (size : n = k + m) (i : Fin k) :
    i.val+1 ≤ hit h i ∧ hit h i ≤ m+(i.val+1) := by
  have l := u.bound (u.index i)
  rw [u.at_index] at l
  have r := (Tangent.bounds u.strict i).2
  exact ⟨l,r.trans (by omega)⟩

theorem Walk.anti (u : Walk h k) (m : ℕ) : Antitone (read m h : Fin k → ℕ) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have lt : hit h i.castSucc < hit h i.succ :=
      u.strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [read,Fin.val_succ,Fin.val_castSucc]
    omega

theorem Walk.equation (u : Walk h k) (size : n = k + m) (i : Fin k) :
    prescribedPivots m (read m h) i = (u.index i).val := by
  simp only [prescribedPivots,read,Nat.sub_sub_self (u.box size i).2]
  rfl

theorem Walk.count_index (u : Walk h k) (t : Fin (n+1)) :
    ThreePlane.Pair.count u.index t = h t := by
  unfold ThreePlane.Pair.count
  have ht := (u.mono (Fin.le_last t)).trans_eq u.stop
  have e : Finset.univ.filter (fun i => u.index i ≤ t) =
      (Finset.univ : Finset (Fin (h t))).image (Fin.castLE ht) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact (u.iff i t).trans ⟨fun lt => ⟨⟨i.val,lt⟩,rfl⟩,
      by rintro ⟨j,rfl⟩; exact j.isLt⟩
  rw [e,Finset.card_image_of_injective _ (Fin.castLE_injective _),Finset.card_univ,
    Fintype.card_fin]

end ThreePlane.Compute.LR.Saturate
