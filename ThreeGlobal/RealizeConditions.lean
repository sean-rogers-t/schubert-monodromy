module

public import ThreeGlobal.RealizeShape

/-!
# Reading the four outer constraints and the padded inner pivots
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module

variable {L : Type} [Field L] {n k m h w u N : ℕ}
  {H : Submodule L (Fin n → L)} {g : Frame L (Fin n)} {a : Fin k → ℕ}

def Rows (g : Frame L (Fin n)) (a : Fin k → ℕ) (m : ℕ)
    (H : Submodule L (Fin n → L)) : Prop :=
  ∀ i, i.val + 1 ≤ finrank L ↥(H ⊓ flag g (prescribedPivots m a i))

theorem zero_row (size : n = k + m) (dim : finrank L H = k) (i : Fin k) :
    i.val + 1 ≤ finrank L ↥(H ⊓ flag g (m+(i.val+1))) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq H (flag g (m+(i.val+1)))
  have h₂ := (H ⊔ flag g (m+(i.val+1))).finrank_le
  rw [flag_dim] at h₁
  simp only [Module.finrank_pi,Fintype.card_fin] at h₂
  omega

theorem rows_rectangle (size : n = k + m) (dim : finrank L H = k)
    (height : h ≤ k) (bound : w ≤ m) :
    Rows g (rectangle k h w) m H ↔ h ≤ finrank L ↥(H ⊓ flag g (m+h-w)) := by
  constructor
  · intro rows
    by_cases z : h = 0
    · omega
    let i : Fin k := ⟨h-1,by omega⟩
    have v := rows i
    rw [prescribedPivots,rectangle,ite_eq_left (show i.val < h by dsimp [i]; omega),
      show i.val+1 = h by dsimp [i]; omega] at v
    exact v
  intro hit i
  rw [prescribedPivots,rectangle]
  by_cases active : i.val < h
  · rw [ite_eq_left active]
    let F := flag g (m+h-w)
    let U := H ⊓ F
    let A := flag g (m+(i.val+1)-w)
    have le : A ≤ F := flag_mono _ (by omega)
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U A
    have h₂ := Submodule.finrank_mono (show U ⊔ A ≤ F from sup_le inf_le_right le)
    have h₃ := Submodule.finrank_mono (show U ⊓ A ≤ H ⊓ A from inf_le_inf inf_le_left le_rfl)
    have hd : finrank L A = m+(i.val+1)-w := (flag_dim _ _).trans (min_eq_left (by omega))
    have hf : finrank L F = m+h-w := (flag_dim _ _).trans (min_eq_left (by omega))
    change h ≤ finrank L U at hit
    change i.val + 1 ≤ finrank L ↥(H ⊓ A)
    omega
  rw [ite_eq_right active,Nat.sub_zero]
  exact zero_row size dim i

theorem rows_pad {r q : ℕ} (size : n = (k+r) + (m+q))
    (dim : finrank L H = k+r) (bound : ∀ i, a i ≤ m) :
    Rows g (pad r a) (m+q) H ↔
      ∀ i, i.val + 1 ≤ finrank L ↥(H ⊓ flag g (q+prescribedPivots m a i)) := by
  have pivot (i : Fin k) : prescribedPivots (m+q) (pad r a) (Fin.castAdd r i) =
      q + prescribedPivots m a i := by
    simp [prescribedPivots,pad]
    have := bound i
    omega
  constructor
  · intro rows i
    have v := rows (Fin.castAdd r i)
    rw [pivot] at v
    exact v
  intro rows i
  cases i using Fin.addCases with
  | left i => rw [pivot]; exact rows i
  | right i =>
    have hz : pad r a (Fin.natAdd k i) = 0 := by simp [pad]
    rw [prescribedPivots,hz,Nat.sub_zero]
    exact zero_row size dim _

variable {ι : Type} [Fintype ι] {a : ι → Fin k → ℕ}

def Hits (g : Fin 4 ⊕ ι → Frame L (Fin (n+(N+N)))) (k u : ℕ)
    (H : Submodule L (Fin (n+(N+N)) → L)) : Prop :=
  (∀ i : Fin 4, i.val < 2 → u ≤ finrank L ↥(H ⊓ flag (g (.inl i)) N)) ∧
  (∀ i : Fin 4, ¬i.val < 2 → k+u ≤ finrank L ↥(H ⊓ flag (g (.inl i)) (n+N)))

theorem solution_iff (s : Shape a n m) (le : u ≤ N)
    (g : Fin 4 ⊕ ι → Frame L (Fin (n+(N+N)))) (H : Submodule L (Fin (n+(N+N)) → L)) :
    Solution g (parts a m N u) (width m N u) H ↔
      finrank L H = k+(u+u) ∧ Hits g k u H ∧
      ∀ i j, j.val+1 ≤ finrank L ↥(H ⊓ flag (g (.inr i))
        (((N-u)+(N-u))+prescribedPivots m (a i) j)) := by
  have sn := s.size
  have size := (shape s le).size
  have left (dim : finrank L H = k+(u+u)) (i : Fin 4) (lt : i.val < 2) :
      Rows (g (.inl i)) (parts a m N u (.inl i)) (width m N u) H ↔
        u ≤ finrank L ↥(H ⊓ flag (g (.inl i)) N) := by
    change Rows _ (outer k m N u i) _ _ ↔ _
    rw [outer,ite_eq_left lt,rows_rectangle size dim (by omega) (by unfold width; omega),
      show width m N u + u - (m+(N-u)) = N by unfold width; omega]
  have right (dim : finrank L H = k+(u+u)) (i : Fin 4) (lt : ¬i.val < 2) :
      Rows (g (.inl i)) (parts a m N u (.inl i)) (width m N u) H ↔
        k+u ≤ finrank L ↥(H ⊓ flag (g (.inl i)) (n+N)) := by
    change Rows _ (outer k m N u i) _ _ ↔ _
    rw [outer,ite_eq_right lt,rows_rectangle size dim (by omega) (by unfold width; omega),
      show width m N u + (k+u) - (N-u) = n+N by unfold width; omega]
  constructor
  · rintro ⟨dim,rows⟩
    exact ⟨dim,⟨fun i lt => (left dim i lt).mp (rows _),
      fun i lt => (right dim i lt).mp (rows _)⟩,
      fun i => (rows_pad size dim (s.bound i)).mp (rows _)⟩
  rintro ⟨dim,hits,rows⟩
  refine ⟨dim,?_⟩
  rintro (i|i)
  · by_cases lt : i.val < 2
    · exact (left dim i lt).mpr (hits.1 i lt)
    exact (right dim i lt).mpr (hits.2 i lt)
  exact (rows_pad size dim (s.bound i)).mpr (rows i)

end ThreePlane.Exchange.Realize
