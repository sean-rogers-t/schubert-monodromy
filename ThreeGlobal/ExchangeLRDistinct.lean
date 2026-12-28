module

public import ThreeGlobal.ExchangeLRHard

/-! The hard instances can be made strictly positive and pairwise
distinct. The bound on their width gives polynomial binary size. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

def weights (l : List ℕ) (t : ℕ) := first l t :: (caps l t ++ [last l t])

theorem nlabels (l : List ℕ) (t : ℕ) :
    (weights l t).length = 2*l.length+3 := by
  simp [weights,caps,columns_length,encoding,tag_length]

theorem width_bound (l : List ℕ) (t : ℕ) :
    (caps l t).sum ≤ scale l * (5^l.length * (l.sum+t+2)) := by
  have b : (encoding l t).1.sum + (encoding l t).2 + (l.sum+t) + 2 ≤
      5^l.length * (l.sum+t+2) := tag_size _ _ (by omega)
  refine (Nat.le_add_right _ (2*l.length+1)).trans ?_
  rw [caps_sum]
  exact Nat.mul_le_mul_left _ (by omega)

theorem tag_nodup (R : ℕ) (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    (tag R l).1.Nodup := by
  induction l with
  | nil => simp [tag]
  | cons a l ih =>
    have tail := ih (fun e he => h e (List.mem_cons_of_mem a he))
    have pos := h a (List.mem_cons_self ..)
    have small (x : ℕ) (hx : x ∈ (tag R l).1) : x ≤ (tag R l).1.sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx
    simp only [tag,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,tail⟩
    · rintro (e|e)
      · omega
      have := small _ e
      omega
    intro e
    have := small _ e
    omega

theorem caps_nodup (l : List ℕ) (t : ℕ) (h : ∀ x ∈ l, 0 < x) :
    (caps l t).Nodup := by
  have e : 1 ∉ (encoding l t).1 := fun hm => (Nat.lt_irrefl 1) (tag_gt _ _ _ hm)
  have d : ((encoding l t).1 ++ [1]).Nodup :=
    List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨e,tag_nodup _ _ h⟩)
  have gt := scale_gt l
  have pos : ∀ x ∈ (encoding l t).1 ++ [1], 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with mem|mem
    · exact enc_pos l t _ mem
    simp at mem
    omega
  apply d.map_on
  intro x hx y hy eq
  have u := Nat.mul_pos (by omega : 0 < scale l) (pos _ hx)
  have v := Nat.mul_pos (by omega : 0 < scale l) (pos _ hy)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < scale l)
  change scale l * x - 1 = scale l * y - 1 at eq
  omega

theorem caps_mod (l : List ℕ) (t x : ℕ) (h : x ∈ caps l t) :
    0 < x ∧ scale l ∣ x+1 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have pos : 0 < y := by
    rcases List.mem_append.mp hy with mem|mem
    · exact enc_pos l t _ mem
    simp at mem
    omega
  have gt := scale_gt l
  have le := Nat.le_mul_of_pos_right (scale l) pos
  exact ⟨by omega,⟨y,by omega⟩⟩

private theorem separate {M x a b : ℕ} (h : a < b) (le : b < M)
    (u : M ∣ x+a) (v : M ∣ x+b) : False := by
  have d := Nat.dvd_sub v u
  have := Nat.le_of_dvd (by omega : 0 < x+b-(x+a)) d
  omega

theorem distinct (l : List ℕ) (t : ℕ) (h : ∀ x ∈ l, 0 < x) (pos : 0 < t) (ht : t ≤ l.sum) :
    (weights l t).Nodup := by
  have nn : 0 < l.length := by cases l <;> simp_all
  have gt := scale_gt l
  have f : scale l ∣ first l t + 0 := dvd_mul_right ..
  have b : scale l ∣ last l t + (2*l.length+1) := by
    have u : scale l ∣ (caps l t).sum + (2*l.length+1) := by rw [caps_sum]; exact dvd_mul_right ..
    rw [(balanced l t ht).1,Nat.add_assoc] at u
    exact (Nat.dvd_add_right f).mp u
  rw [weights,List.nodup_cons]
  constructor
  · intro e
    rcases List.mem_append.mp e with mem|mem
    · exact separate (by decide : 0 < 1) (by omega) f (caps_mod _ _ _ mem).2
    have eq := List.mem_singleton.mp mem
    rw [eq] at f
    exact separate (by omega) gt f b
  apply List.perm_append_comm.nodup_iff.mpr
  rw [List.singleton_append,List.nodup_cons]
  exact ⟨fun mem => separate (by omega) gt (caps_mod _ _ _ mem).2 b,caps_nodup l t h⟩

end ThreePlane.Compute.LR.Margins
