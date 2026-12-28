module

public import ThreeGlobal.ExchangeLRCompact
public import ThreeGlobal.ExchangeLRCollision
public import ThreeGlobal.ExchangeLRFlags
public import ThreeGlobal.ExchangeLRFlagsDense
public import ThreeGlobal.ExchangeLRPathInduction

/-! Degree conservation for two-row Pieri problems, including empty fibers. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality

open Chart Chart.Collision Topology Filter

variable {ι : Type} [Fintype ι] {m n q t : ℕ} {d : ι → ℕ} {p : ι → Fin 2 → ℕ}

theorem square_of_shape (s : Shape p n m) (hq : q = ∑ i, p i 1) (hd : d = Pieri.weight p) :
    Square n q d := by
  rw [Square,hd,hq]
  obtain ⟨a,b⟩ := Pieri.areas s
  have := s.size
  omega

/-- Once a finite configuration is rigid and all its lines are determined,
nearby independent rows give a bijection with the generic solution set. -/
theorem good_degree {x : Data n q d} (s : Shape p n m) (hq : q = ∑ i, p i 1)
    (hd : d = Pieri.weight p) (reg : Good x) (fin : (Planes x).Finite) :
    Nat.card ↥(Planes x) = genericDegree ℚ n m p := by
  have h := locally_constant (square_of_shape s hq hd) reg fin
  obtain ⟨y,eq,free⟩ := mem_closure_iff_nhds.mp (free_dense x) _ h
  exact eq.symm.trans (planes_generic s hq hd free).2

/-- A shared vector either survives in the quotient (fusion) or is killed
(shortening). Both loci are disjoint and every solution contributes once. -/
theorem jump : Jump := by
  intro I _ w a b c s f g
  have qs : 0 = ∑ i, start a b c i 1 := by simp [Fintype.sum_option,start]
  have qf : 0 = ∑ i, fused a b c i 1 := by simp [Fintype.sum_option,fused]
  have qg : 1 = ∑ i, short a b c i 1 := by simp [Fintype.sum_option,short]
  have u := square_of_shape f qf (merged_fused a b c)
  have v := square_of_shape g qg (pair_short a b c)
  obtain ⟨x,h⟩ := (free_dense (n := 2+w) (q := 0) (d := merged a b c)).nonempty
  obtain ⟨ff,df⟩ := planes_generic f qf (merged_fused a b c) h
  obtain ⟨fg,dg⟩ := planes_generic g qg (pair_short a b c) (shorter_free h)
  have reg : Good (special x) := fun hp hs => regular h u v hp hs
  have fin : (Planes (special x)).Finite := by rw [planes]; exact ff.union fg
  rw [← good_degree s qs (pair_start a b c) reg fin,← df,← dg,planes]
  exact Set.ncard_union_eq (disjoint h u) ff fg

/-- All two-row Schubert problems in characteristic zero, in any label order. -/
theorem degree (K : Type) [Field K] [CharZero K] (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = count (List.ofFn fun i => Pieri.weight p (e i)) :=
  degree_eq_count_of_charZero jump K s e

end ThreePlane.Compute.LR
