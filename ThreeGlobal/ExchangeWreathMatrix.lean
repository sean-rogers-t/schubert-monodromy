module

public import ThreeGlobal.ExchangeWreathLift

/-!
# Recovering a matching from distances between two fibers

A row transposition preserving a matrix together with at most one column
transposition can change exactly two columns when the rows differ.
For at least three rows, a row is identified by the unique column in
which its entry differs from every other row. With two rows we select
the column in which its entry is smaller.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Finset

variable {Λ D : Type} [DecidableEq Λ] {M : Λ → Λ → D} {a b u v : Λ}

/-- All row swaps can be compensated by at most a single column swap. -/
def Rows (M : Λ → Λ → D) : Prop :=
  ∀ a b, a ≠ b → ∃ p : Perm Λ, (p = 1 ∨ ∃ x y, p = swap x y) ∧
    ∀ i j, M (swap a b i) (p j) = M i j

/-- Detect whether a pair of rows differs anywhere. -/
def Varies (M : Λ → Λ → D) := ∃ a b u, M a u ≠ M b u

omit [DecidableEq Λ] in
theorem Varies.at_row (h : Varies M) (a : Λ) : ∃ b u, M a u ≠ M b u := by
  obtain ⟨x,y,u,ne⟩ := h
  by_cases e : M a u = M x u
  · exact ⟨y,u,fun f => ne (e.symm.trans f)⟩
  exact ⟨x,u,e⟩

theorem Rows.partner (h : Rows M) (ne : M a u ≠ M b u) :
    ∃ v, u ≠ v ∧ ∀ i j, M (swap a b i) (swap u v j) = M i j := by
  have ab : a ≠ b := fun e => ne (e ▸ rfl)
  obtain ⟨p,ph,eq⟩ := h a b ab
  have pu : p u ≠ u := by
    intro e
    have he := eq a u
    rw [swap_apply_left,e] at he
    exact ne he.symm
  rcases ph with rfl | ⟨x,y,rfl⟩
  · exact (pu rfl).elim
  obtain ⟨xy,rfl | rfl⟩ := swap_apply_ne_self_iff.mp pu
  · exact ⟨y,xy,eq⟩
  exact ⟨x,xy.symm,by rw [swap_comm u x]; exact eq⟩

/-- Two differing columns force the precise compensation. -/
theorem Rows.cross (h : Rows M) (hu : M a u ≠ M b u) (hv : M a v ≠ M b v)
    (uv : u ≠ v) : M a u = M b v ∧ M a v = M b u := by
  obtain ⟨w,_,eq⟩ := h.partner hu
  have vw : v = w := by
    by_contra ne
    have e := eq a v
    rw [swap_apply_left,swap_apply_of_ne_of_ne uv.symm ne] at e
    exact hv e.symm
  subst w
  exact ⟨by simpa only [swap_apply_left] using (eq a u).symm,
    by simpa only [swap_apply_left,swap_apply_right] using (eq a v).symm⟩

/-- Rows constant across these columns must all have the same value. -/
theorem Rows.constant_rest (h : Rows M) {c d : Λ} (uv : u ≠ v)
    (hc : M c u = M c v) (hd : M d u = M d v) : M c u = M d u := by
  by_contra ne
  have nv : M c v ≠ M d v := by rwa [← hc,← hd]
  exact ne ((h.cross ne nv uv).1.trans hd.symm)

variable [Fintype Λ] [LinearOrder D]

/-- Canonical recognition of the matching. -/
def Chosen (M : Λ → Λ → D) (a u : Λ) : Prop :=
  ∀ b, b ≠ a → M a u ≠ M b u ∧ (Fintype.card Λ = 2 → M a u < M b u)

theorem pair_exhausts (two : Fintype.card Λ = 2) (ab : a ≠ b) (x : Λ) :
    x = a ∨ x = b := by
  have all : ({a,b} : Finset Λ) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,card_pair ab,two])
  exact mem_insert.mp (show x ∈ ({a,b} : Finset Λ) by rw [all]; exact mem_univ _)
    |>.imp id mem_singleton.mp

theorem third_of_not_two (two : Fintype.card Λ ≠ 2) (ab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have all : ({a,b} : Finset Λ) = univ := by
    apply (subset_univ _).antisymm
    intro x _
    by_cases xa : x = a
    · exact mem_insert.mpr (.inl xa)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (h x xa)))
  exact two (by rw [← card_univ,← all,card_pair ab])

theorem Rows.exists_chosen (h : Rows M) (varies : Varies M) (a : Λ) :
    ∃ u, Chosen M a u := by
  obtain ⟨b,u,ne⟩ := varies.at_row a
  have ab : a ≠ b := fun e => ne (e ▸ rfl)
  obtain ⟨v,uv,eq⟩ := h.partner ne
  have av : M a v = M b u := by simpa only [swap_apply_left,swap_apply_right] using eq b u
  have bv : M b v = M a u := by simpa only [swap_apply_left] using eq a u
  by_cases two : Fintype.card Λ = 2
  · suffices ∃ w, M a w < M b w by
      obtain ⟨w,hw⟩ := this
      refine ⟨w,fun c ca => ?_⟩
      rw [(pair_exhausts two ab c).resolve_left ca]
      exact ⟨hw.ne,fun _ => hw⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨u,lt⟩
    exact ⟨v,by rwa [av,bv]⟩
  have rest (c : Λ) (ca : c ≠ a) (cb : c ≠ b) : M c u = M c v := by
    simpa only [swap_apply_of_ne_of_ne ca cb,swap_apply_left] using (eq c u).symm
  by_cases key : ∀ c, c ≠ a → M a u ≠ M c u
  · exact ⟨u,fun c ca => ⟨key c ca,fun h => (two h).elim⟩⟩
  push Not at key
  obtain ⟨c,ca,hc⟩ := key
  have cb : c ≠ b := fun e => ne (e ▸ hc)
  refine ⟨v,fun d da => ⟨?_,fun h => (two h).elim⟩⟩
  by_cases db : d = b
  · rwa [db,av,bv,ne_comm]
  rw [av,← rest d da db,h.constant_rest uv (rest d da db) (rest c ca cb),← hc]
  exact ne.symm

theorem Rows.unique_chosen (h : Rows M) (varies : Varies M)
    (hu : Chosen M a u) (hv : Chosen M a v) : u = v := by
  by_contra uv
  obtain ⟨b,x,ne⟩ := varies.at_row a
  have ba : b ≠ a := fun e => ne (e ▸ rfl)
  have cross := h.cross (hu b ba).1 (hv b ba).1 uv
  by_cases two : Fintype.card Λ = 2
  · have lt := (hu b ba).2 two
    rw [cross.1,← cross.2] at lt
    exact (hv b ba).2 two |>.not_ge lt.le
  obtain ⟨c,ca,cb⟩ := third_of_not_two two ba.symm
  obtain ⟨w,_,eq⟩ := h.partner (hu b ba).1
  have vw : v = w := by
    by_contra vn
    have e := eq a v
    rw [swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm uv) vn] at e
    exact (hv b ba).1 e.symm
  subst w
  have cv : M c v = M c u := by
    simpa only [swap_apply_of_ne_of_ne ca cb,swap_apply_left] using eq c u
  have he := h.cross (hu c ca).1 (hv c ca).1 uv
  exact (hu c ca).1 (he.1.trans cv)

theorem Rows.matching (h : Rows M) (varies : Varies M) (a : Λ) :
    ∃! u, Chosen M a u := by
  obtain ⟨u,hu⟩ := h.exists_chosen varies a
  exact ⟨u,hu,fun _ hv => h.unique_chosen varies hv hu⟩

end ThreePlane.Exchange.Wreath
