module

public import ThreeGlobal.ExchangeWindowRead
public import ThreeGlobal.ExchangeLocalAlgorithm
public import ThreeGlobal.ExchangeLocalTestsApart

/-! From actual, possibly sparse intersection dimensions at generic flags
to the complete alphabet information visible in a given window. -/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open Equiv ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Local

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n L : ℕ} {a : ι → Fin k → ℕ}

def symbols (n m : ℕ) (a : ι → Fin k → ℕ) := (List.range k).filter (seen n m a)
def splitAt (n m : ℕ) (a : ι → Fin k → ℕ) (i : ℕ) := boundary n m a (i+1)
def inspectAt (n m : ℕ) (a : ι → Fin k → ℕ) : Probe :=
  fun i r t => apart n m a (i+1) (r+1) t

def window (n m : ℕ) (a : ι → Fin k → ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  recover (splitAt n m a) (inspectAt n m a) L (symbols n m a)

variable {K : Type} [Field K] [CharZero K] {xs : List (ℕ × ℕ)}

theorem observe (s : Shape a n m)
    {z : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (geometricCell K ι n) a m) → ℕ}
    (num : Numbering (geometricAction K n m a) xs z)
    (o : OrderData Local.delta z k (offDiagonal xs)) (L : ℕ) :
    (symbols n m a).length = offDiagonal xs ∧
    Observes z L (symbols n m a) (splitAt n m a) (inspectAt n m a) := by
  obtain ⟨w,hw,hits⟩ := palette num o (seen_iff K s)
  have len : (symbols n m a).length = offDiagonal xs := by
    rw [symbols,hw,List.length_map,List.length_range]
  have match_symbol (i : ℕ) (hi : i < (symbols n m a).length) :
      ∃ x y, z x y = i+1 ∧ Local.delta x y = atIndex (symbols n m a) i + 1 := by
    rw [len] at hi
    rw [atIndex,symbols,hw,List.getElem?_eq_getElem (by rwa [List.length_map,
      List.length_range]),List.getElem_map,List.getElem_range]
    exact hits i hi
  refine ⟨len,?_,?_⟩
  · intro i hi
    obtain ⟨x,y,hz,hd⟩ := match_symbol i hi
    have lt (p q) : Local.delta p q < atIndex (symbols n m a) i + 1 ↔ z p q < i+1 := by
      rw [← hd,← hz,o.same]
    rw [splitAt,boundary_iff K s]
    change Closed (Local.delta (K := K) (a := a) (m := m) (n := n)) _ ↔ _
    simp only [Closed,lt]
  intro i hi r hr t _
  have eq (j : ℕ) (hj : j < (symbols n m a).length) (p q) :
      Local.delta p q = atIndex (symbols n m a) j + 1 ↔ z p q = j+1 := by
    obtain ⟨x,y,hz,hd⟩ := match_symbol j hj
    rw [← hd,← hz,o.eq]
  rw [inspectAt,apart_iff K s]
  change Apart (Local.delta (K := K) (a := a) (m := m) (n := n)) _ _ _ ↔ _
  simp only [Apart,eq i hi,eq r hr]

theorem window_of_tower (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    (L : ℕ) : window n m a L = truncate L xs := by
  let F := AlgebraicClosure K
  obtain ⟨_,samed,_⟩ := ThreePlane.Exchange.flag_constants K F s
  have t := h.transfer samed
  have pos : 0 < genericDegree F n m a :=
    Nat.card_pos_iff.mpr ⟨t.full.nonempty,(geometric_cell_finite F s).1⟩
  obtain ⟨ys,z,num,o⟩ := geometry s pos
  obtain rfl := t.unique num.tower
  obtain ⟨len,obs⟩ := observe s num o L
  exact recover_eq num obs len

end ThreePlane.Compute.LocalTests
