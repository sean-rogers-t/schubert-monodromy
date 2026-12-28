module

public import ThreeGlobal.ExchangeLRTangentSmooth
public import ThreeGlobal.ExchangeLRTangentRates

/-!
# The coupled inverse function theorem in free entries

At zero the derivative in the unknowns is block diagonal. The two
independent collections of coordinates may have unrelated sizes,
and either collection of incidence equations may be empty.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Module
open scoped Topology

variable {ι κ : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {S : κ → Fin k → Fin n} {b : Mode} {F : ι → Mat n n} {G : κ → Mat n n}

theorem at_zero (hp : StrictMono P) (F : ι → Mat n n) (G : κ → Mat n n)
    (w : Pair P R S) :
    system P R S F G (0,w) = (equations F w.1,equations G w.2) := by
  rw [system]
  simp only [left_zero hp,right_zero hp,equations]

theorem along_pair [Fintype ι] [Fintype κ] (hp : StrictMono P) (F : ι → Mat n n) (G : κ → Mat n n)
    (w v : Pair P R S) :
    HasDerivAt (fun t : ℂ => system P R S F G (0,w+t • v))
      (rate F w.1 v.1,rate G w.2 v.2) 0 := by
  simp only [at_zero hp]
  exact (along F w.1 v.1).prodMk (along G w.2 v.2)

variable [Fintype ι]

theorem injective_rate (hp : StrictMono P) (hr : ∀ i, StrictMono (R i)) (hF : Free F)
    (e : (∑ i, codim (R i)) = dim b P) {w : Vars b P R}
    (sol : equations F w = 0) (v : Vars b P R) (hv : rate F w v = 0) : v = 0 := by
  have hx : Normal b P (point w) := normal_fill b hp.injective w.1
  have hz (i : ι) : Upper (R i) (witness w i) := normal_fill .upper (hr i).injective _
  have r := (regular hp hr hF hx hz ((residual_zero F (point w) w).mp sol)).2 e
  exact rate_zero r v hv

variable [Fintype κ]

theorem inverse (hp : StrictMono P) (hr : ∀ i, StrictMono (R i)) (hs : ∀ i, StrictMono (S i))
    (hF : Free F) (hG : Free G)
    (e : (∑ i, codim (R i)) = dim .upper P) (e' : (∑ i, codim (S i)) = dim .lower P)
    {w : Pair P R S} (sol : system P R S F G (0,w) = 0) :
    ∃ f : ℂ → Pair P R S, f 0 = w ∧ ContinuousAt f 0 ∧
      (∀ᶠ t in 𝓝 0, system P R S F G (t,f t) = 0) ∧
      ∀ᶠ z in 𝓝 ((0:ℂ),w), system P R S F G z = 0 → z.2 = f z.1 := by
  have sq : finrank ℂ (Pair P R S) = finrank ℂ (Out ι n k × Out κ n k) := by
    rw [finrank_prod,square hp hr e,square hp hs e',finrank_prod]
  refine Chart.inverse_branch sq (smooth_system P R S F G) (along_pair hp F G w) ?_ sol
  intro v hv
  rw [at_zero hp] at sol
  exact Prod.ext (injective_rate hp hr hF e (congrArg Prod.fst sol) v.1 (congrArg Prod.fst hv))
    (injective_rate hp hs hG e' (congrArg Prod.snd sol) v.2 (congrArg Prod.snd hv))

end ThreePlane.Compute.LR.Tangent
