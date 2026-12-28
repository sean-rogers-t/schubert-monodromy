module

public import ThreeGlobal.ExchangeLRChart
public import ThreeGlobal.ExchangeLRFlagsSquare
public import ThreeGlobal.ExchangePieriTwo
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Counting the quotient-plane solutions of an independent array

Assign the common columns to the initial flag blocks prescribed by the
second row. At each label append the corresponding block of d + 1
columns. After completion to independent square arrays these are exactly
the two relevant steps of the transposed geometric Schubert problem.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open ThreePlane.Exchange.Realize ThreePlane.Exchange.Realize.Spread

variable {ι : Type} [Fintype ι] {n m q : ℕ} {a : ι → Fin 2 → ℕ} {d : ι → ℕ}
    {x : Data n q d}

private abbrev Common (a : ι → Fin 2 → ℕ) := Σ i, Fin (a i 1)

private theorem assign (hq : q = ∑ i, a i 1) : Nonempty (Common a ≃ Fin q) := by
  classical
  exact ⟨Fintype.equivFinOfCardEq (by simp [Common,Fintype.card_sigma,hq])⟩

private def start (s : Shape a n m) (p : Common a) : Fin n :=
  ⟨p.2.val,by have := s.bound p.1 1; have := s.size; omega⟩

private def nextRow (s : Shape a n m) (hd : d = Pieri.weight a) (i : ι)
    (j : Fin (d i + 1)) : Fin n :=
  ⟨a i 1 + j.val,by
    have := s.bound i 0
    have := s.size
    have h := Pieri.weight_add s i
    rw [← hd] at h
    omega⟩

private def place (s : Shape a n m) (hd : d = Pieri.weight a) (e : Common a ≃ Fin q) :
    Index q d → ι × Fin n
  | .inl j => ((e.symm j).1,start s (e.symm j))
  | .inr ⟨i,j⟩ => (i,nextRow s hd i j)

private theorem place_injective (s : Shape a n m) (hd : d = Pieri.weight a)
    (e : Common a ≃ Fin q) : Function.Injective (place s hd e) := by
  rintro (j|⟨i,j⟩) (k|⟨l,k⟩)
  · obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective j
    obtain ⟨⟨l,v⟩,rfl⟩ := e.surjective k
    rw [place,place,e.symm_apply_apply,e.symm_apply_apply]
    simp only [Prod.mk.injEq,start,Fin.mk.injEq]
    rintro ⟨rfl,h⟩
    have huv : u = v := Fin.ext h
    rw [huv]
  · obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective j
    rw [place,place,e.symm_apply_apply]
    simp only [Prod.mk.injEq,start,nextRow,Fin.mk.injEq]
    rintro ⟨rfl,h⟩
    omega
  · obtain ⟨⟨l,v⟩,rfl⟩ := e.surjective k
    rw [place,place,e.symm_apply_apply]
    simp only [Prod.mk.injEq,start,nextRow,Fin.mk.injEq]
    rintro ⟨rfl,h⟩
    omega
  · simp only [place,Prod.mk.injEq,nextRow,Fin.mk.injEq]
    rintro ⟨rfl,h⟩
    rw [Fin.ext (Nat.add_left_cancel h)]

private theorem complete (s : Shape a n m) (hd : d = Pieri.weight a)
    (e : Common a ≃ Fin q) (free : Free x) :
    ∃ y : Short ℂ ι n n, AlgebraicIndependent ℚ y ∧
      (∀ p : Common a, Realize.col y p.1 (start s p) = x (.inl (e p))) ∧
      ∀ i j, Realize.col y i (nextRow s hd i j) = x (.inr ⟨i,j⟩) := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _)
  let f : Index q d × Fin n → ι × Fin n × Fin n :=
    fun t => ((place s hd e t.1).1,(place s hd e t.1).2,t.2)
  have inj : Function.Injective f := by
    rintro ⟨p,j⟩ ⟨p',j'⟩ h
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (place_injective s hd e (Prod.ext h.1 h.2.1)) h.2.2
  obtain ⟨y,hy,h⟩ := extend_free free inj
  refine ⟨y,hy,fun p => ?_,fun i j => funext fun r => h (.inr ⟨i,j⟩,r)⟩
  funext r
  have hp := h (.inl (e p),r)
  simp only [f,place,e.symm_apply_apply] at hp
  exact hp

private theorem columns (s : Shape a n m) (hd : d = Pieri.weight a)
    (e : Common a ≃ Fin q) {y : Short ℂ ι n n}
    (hy : ∀ p : Common a, Realize.col y p.1 (start s p) = x (.inl (e p)))
    (hz : ∀ i j, Realize.col y i (nextRow s hd i j) = x (.inr ⟨i,j⟩))
    {g : ι → Frame ℂ (Fin n)}
    (flags : ∀ i t (ht : t ≤ n), flag (g i) t = (columnPrefix y i ht).mulVecLin.range)
    (i : ι) (H : Submodule ℂ (V n)) :
    (flag (g i) (a i 1) ≤ H ∧ H ⊔ flag (g i) (a i 0 + 1) ≠ ⊤) ↔
      (∀ j : Fin (a i 1), x (.inl (e ⟨i,j⟩)) ∈ H) ∧
      ∃ L : Submodule ℂ (V n), H ≤ L ∧ L ≠ ⊤ ∧ ∀ j, x (.inr ⟨i,j⟩) ∈ L := by
  have b₀ := s.bound i 0
  have b₁ := s.bound i 1
  have hn := s.size
  have w : d i + a i 1 = a i 0 := hd.symm ▸ Pieri.weight_add s i
  rw [flags i (a i 1) (by omega),flags i (a i 0 + 1) (by omega),
    prefix_column,prefix_column]
  constructor
  · rintro ⟨small,big⟩
    refine ⟨fun j => small ?_,_,le_sup_left,big,fun j => Submodule.mem_sup_right ?_⟩
    · rw [← hy]
      exact Submodule.subset_span ⟨_,j.isLt,rfl⟩
    · rw [← hz]
      exact Submodule.subset_span ⟨_,show a i 1 + j.val < a i 0 + 1 by omega,rfl⟩
  rintro ⟨small,L,hL,proper,big⟩
  have hs : columnFlag y i {j | j.val < a i 1} ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have h := small ⟨j.val,hj⟩
    rw [← hy] at h
    exact h
  refine ⟨hs,fun top => proper (top_le_iff.mp ?_)⟩
  rw [← top]
  refine sup_le hL (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,hj,rfl⟩
  change j.val < a i 0 + 1 at hj
  by_cases h : j.val < a i 1
  · exact hL (hs (Submodule.subset_span ⟨_,h,rfl⟩))
  let k : Fin (d i + 1) := ⟨j.val - a i 1,by omega⟩
  have eq : j = nextRow s hd i k := Fin.ext (by dsimp [nextRow,k]; omega)
  rw [eq,hz]
  exact big _

/-- Every independent array realizes the entire generic geometric fiber.
The common block can have arbitrary size, including zero. -/
theorem planes_generic (s : Shape a n m) (hq : q = ∑ i, a i 1)
    (hd : d = Pieri.weight a) (free : Free x) :
    (Planes x).Finite ∧ Nat.card ↥(Planes x) = genericDegree ℚ n m a := by
  obtain ⟨e⟩ := assign hq
  obtain ⟨y,free_y,hy,hz⟩ := complete s hd e free
  obtain ⟨c⟩ := square_exists free_y
  let g := cellFrame (cellOver ℂ (coords c.y))
  let b := fun i => transpose m (a i)
  obtain ⟨v,_⟩ := flag_equiv (transpose_shape s) c.f c.chart c.columns
  have eq : Planes x = solutions g b 2 := by
    ext H
    change _ ↔ Solution g b 2 H
    have hn := s.size
    constructor
    · rintro ⟨hH,hq,h⟩
      have hdH : finrank ℂ H = m := by omega
      refine ⟨hdH,fun i => ?_⟩
      exact (two_row_rank hn (s.rows i) (s.bound i) (g i) hH).mpr
        ((columns s hd e hy hz c.flags i H).mpr ⟨fun _ => hq _,h i⟩)
    intro h
    have hH : finrank ℂ H + 2 = n := by rw [h.1]; omega
    have test (i : ι) := (columns s hd e hy hz c.flags i H).mp
      ((two_row_rank hn (s.rows i) (s.bound i) (g i) hH).mp (h.2 i))
    refine ⟨hH,fun j => ?_,fun i => (test i).2⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective j
    exact (test i).1 k
  rw [eq]
  have hf : Finite (Geo ℚ n 2 b) := (geometric_cell_finite ℚ (transpose_shape s)).1
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ v),
    (Nat.card_congr v).symm.trans (dual_degree ℚ s.size s.rows s.bound).symm⟩

end ThreePlane.Compute.LR.Chart
