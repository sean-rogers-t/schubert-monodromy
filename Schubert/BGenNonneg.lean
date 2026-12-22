module

public import Schubert.BGenCount
public import Schubert.BGenCover

@[expose] public section

/-! # Nonnegativity for every relaxed Schubert problem

A second expression for the genus makes invariance under zero parts
transparent. Remove them, then append a moving hyperplane condition.
The connected covering inequality applied to that pencil proves the
nonnegativity of the signed formula, even for the empty list.
-/

noncomputable section
namespace Schubert.BGen
open BCut Set
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k m : ℕ}

/-- A weighted sum over the positive parts, with the complementary rank. -/
theorem g_dual (k m : ℕ) [NeZero k] (b : ι → ℕ) :
    g k m b = 1 - (m : ℤ) * h k m b + ∑ j, (b j : ℤ) * q k m b j := by
  have id : ∑ j, ((b j : ℤ) + 1) * q k m b j =
      ((Fintype.card ι : ℤ) + m - k) * h k m b := by
    simp_rw [q_eq]
    exact BAlt.identity k m b
  simp only [add_mul,one_mul,Finset.sum_add_distrib] at id
  unfold g
  linarith

section Padding

variable {b : ι → ℕ} {c : κ → ℕ} (f : ι → κ) (fi : Function.Injective f)
    (eq : ∀ j, c (f j) = b j) (off : ∀ j ∉ range f, c j = 0)

include fi eq off

theorem h_padding (k m : ℕ) : h k m b = h k m c := by
  unfold h Presentation.number
  rw [Fintype.prod_option,Fintype.prod_option]
  congr 3
  refine Fintype.prod_of_injective f fi _ _ ?_ ?_
  · intro j hj
    simp [BCut.add,off j hj]
  · intro j
    simp [BCut.add,eq j]

theorem q_padding (k m : ℕ) (j : ι) : q k m b j = q k m c (f j) := by
  unfold q
  rw [eq]
  split
  · unfold Presentation.number
    congr 2
    refine Fintype.prod_of_injective f fi _ _ ?_ ?_
    · intro u hu
      have ne : u ≠ f j := fun e => hu ⟨j,e.symm⟩
      simp [raiseAt,ne,off u hu]
    · intro u
      simp [raiseAt,fi.eq_iff,eq u]
  rfl

/-- Reordering and adding any number of zero parts preserve the genus. -/
theorem g_padding (k m : ℕ) [NeZero k] : g k m b = g k m c := by
  rw [g_dual,g_dual,h_padding f fi eq off]
  congr 1
  refine Fintype.sum_of_injective f fi _ _ ?_ ?_
  · intro j hj
    simp [off j hj]
  · intro j
    rw [eq,q_padding f fi eq off]

end Padding

/-- For a positive list the degree and branch formulas apply to the
pencil obtained by adding one moving condition of codimension one. -/
theorem g_nonneg_pos (hk : 0 < k) (hm : 0 < m) (b : ι → ℕ)
    (pos : ∀ j, 0 < b j) (cap : ∀ j, b j ≤ m) (tot : (∑ j, b j) + 1 = k*m) :
    0 ≤ g k m b := by
  let a := BCut.add b
  have ha : ∀ j, 0 < a j := by
    rintro (_|j)
    · exact one_pos
    exact pos j
  have hb : ∀ j, a j ≤ m := by
    rintro (_|j)
    · exact hm
    exact cap j
  have hc : ∑ j, a j = k*m := by
    rw [Fintype.sum_option,add_comm]
    exact tot
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  obtain ⟨U,gen,ok⟩ := general_count hk' hm' ha (by simpa using hb) (by simpa using hc) none
  obtain ⟨P,hP⟩ := gen.1
  obtain ⟨H,cnt⟩ := ok P hP
  let := H.compact
  have bound := (sphere_cover H).lower
  rw [Fintype.card_fin,Fintype.card_fin,half_eq _ _ ha hb] at cnt
  rw [Fintype.card_fin,Fintype.card_fin] at bound
  let := (⟨hk.ne'⟩ : NeZero k)
  have eg : g k m b = g k m (reduced a none) := by
    refine g_padding some (Option.some_injective ι) ?_ ?_ k m
    · intro j
      simp [reduced,a,BCut.add]
    · rintro (_|j) hj
      · simp [reduced,a,BCut.add]
      exact (hj ⟨j,rfl⟩).elim
  rw [eg]
  omega

theorem g_nonneg (hk : 0 < k) (hm : 0 < m) (b : ι → ℕ)
    (cap : ∀ j, b j ≤ m) (tot : (∑ j, b j) + 1 = k*m) : 0 ≤ g k m b := by
  let c : {j // 0 < b j} → ℕ := fun j => b j.val
  have off : ∀ j ∉ range (Subtype.val : {j // 0 < b j} → ι), b j = 0 := by
    intro j hj
    exact Nat.eq_zero_of_not_pos (fun h => hj ⟨⟨j,h⟩,rfl⟩)
  have eq : ∀ j, b j.val = c j := fun _ => rfl
  have sum : ∑ j, c j = ∑ j, b j :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective c b off (fun _ => rfl)
  let := (⟨hk.ne'⟩ : NeZero k)
  rw [← g_padding Subtype.val Subtype.val_injective eq off k m]
  exact g_nonneg_pos hk hm c (fun j => j.property) (fun j => cap _) (by rw [sum,tot])

end Schubert.BGen
