module

public import Schubert.BKPCore

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

theorem product_zero (k m : ℕ) (b : Fin 0 → ℕ) : product b = (1 : Mat k m) := by
  simp [product]

theorem product_succ (b : Fin (s+1) → ℕ) :
    (product b : Mat k m) = H (b 0) * product (fun i : Fin s => b i.succ) := by
  simp [product,List.ofFn_succ]

end Schubert.KP
