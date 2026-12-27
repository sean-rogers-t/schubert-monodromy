module

public import ThreeGlobal.BranchCoreResidual

import Schubert.PenSimpleGeneric

/-!
# A balanced incidence at a divisorial point has at most one tangent direction
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


variable [Fintype ι] [CharZero K]

def linearSystem (I S : Packet ι n L) : Submodule L (Changes ι n L) :=
  Submodule.pi Set.univ (fun v => stable (I v) (S v))

def constraints (H : Packet ι n L) : Submodule L (Motions ι n L) :=
  Submodule.pi Set.univ (fun b => stable (H (armSource b)) (H (armTarget b)))

def tangents (ar : ι → Arrows n L) (H : Packet ι n L) :=
  (constraints H).comap (delta ar)

omit [CharZero K] in
theorem dimensions (h : Balanced ar H) :
    (finrank L (Changes ι n L) : ℤ) - finrank L (linearSystem H H) =
    (finrank L (Motions ι n L) : ℤ) - finrank L (constraints H) := by
  have v := joint_excess H H
  rw [h.zero,inf_idem,sup_idem,h.zero,zero_add,sub_zero] at v
  rw [linearSystem,constraints,pi_codimension,pi_codimension]
  apply sub_eq_zero.mp
  have eq : joint H H = fun u v => stable (H u) (H v) := funext fun _ => funext fun _ => inf_idem _
  rw [eq] at v
  simpa only [excess,coRank,finrank_matrix,finrank_self,mul_one,Nat.cast_one,one_mul,
    Fintype.card_fin,Nat.cast_mul,mul_comm] using v

theorem tangent_bound (ht : (entryIdeal K (entries ar)).height = 1) (h : Balanced ar H) :
    finrank L (tangents ar H) ≤ finrank L (linearSystem H H) + 1 := by
  classical
  obtain ⟨U,hU⟩ := defect_one ht
  let B := constraints H
  let C := Submodule.span L ({U} : Set (Motions ι n L))
  have b : (finrank L (Motions ι n L) : ℤ) - finrank L ↥(B ⊔ C) ≤
      (finrank L (Changes ι n L) : ℤ) - finrank L (tangents ar H) := by
    apply quotient_bound (delta ar)
    · exact fun _ hx => Submodule.mem_sup_left hx
    intro N
    obtain ⟨c,hc⟩ := hU N
    obtain ⟨Z,hz⟩ := (mem_attained _).mp (hc H h.keep)
    refine ⟨Z,Submodule.mem_sup.mpr ⟨N - c • U - delta ar Z,fun i _ => hz i,c • U,?_,?_⟩⟩
    · exact C.smul_mem c (Submodule.subset_span (Set.mem_singleton U))
    abel
  have eq := Submodule.finrank_sup_add_finrank_inf_eq B C
  have cc : finrank L C ≤ 1 := by
    simpa using (finrank_span_le_card (R := L) ({U} : Set (Motions ι n L)))
  have a := dimensions h
  unfold B at eq b
  omega

theorem tangent_forced (ht : (entryIdeal K (entries ar)).height = 1) (h : Balanced ar H)
    (hs : H ≤ S) {X : Changes ι n L} (tx : X ∈ tangents ar H)
    (nonzero : X ∉ linearSystem H S) :
    ∀ Z ∈ tangents ar H, Z ∈ linearSystem H S → Z ∈ linearSystem H H := by
  have le : linearSystem H H ≤ tangents ar H ⊓ linearSystem H S := by
    intro Z hz
    exact ⟨fun b _ => preserves_change h.keep h.keep Z (fun v => hz v (Set.mem_univ _)) b,
      fun v _ x hx => hs v (hz v (Set.mem_univ _) x hx)⟩
  have lt : tangents ar H ⊓ linearSystem H S < tangents ar H :=
    lt_of_le_of_ne inf_le_left (fun e => nonzero (show X ∈ tangents ar H ⊓ linearSystem H S from
      e.symm ▸ tx).2)
  have b := Submodule.finrank_lt_finrank_of_lt lt
  have d := tangent_bound ht h
  intro Z hz ys
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact ⟨hz,ys⟩

end Branch

end ThreePlane.Exchange
