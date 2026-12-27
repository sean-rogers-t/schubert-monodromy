module

public import ThreeGlobal.ExchangeGaugeReverse
public import ThreeGlobal.ExchangeReservoirMove
public import ThreeGlobal.ExchangeCovariance
public import ThreeGlobal.ExchangeObserveRank
public import ThreeGlobal.ExchangeRankInduction

/-!
# Concrete rank tests on a common family

Each rank divisor moves separately to the same prescribed tested
family. Its opposite block and differential can depend on the
displacement. The weight-zero argument takes place back on the
ordinary pair, where the marked family is free.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t : VectorZ ι n} {f : fixing K ar}

namespace PacketChart

variable [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]
    (g : PacketChart K r) (q : Problem K ar r) {H : Fiber ar r}
    (hf : f ∈ arrowInertia K ar) (mv : action K ar r f H ≠ H)
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (gen : incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) =
      Ideal.span {p})

include q hf mv gen

theorem test_inside {M : Block.Family g.inside E} (big : Cardinal.aleph0 ≤ Algebra.trdeg K E)
    (mi : AlgebraicIndependent K (values M)) :
    ∃ test : RankTest M,
      test.kernel = asInt g.inside - shift H.val (action K ar r f H).val ∧
      ∀ Y Z : Fiber ar r, Depends (Equiv.refl _) true p (asInt g.inside - shift Y.val Z.val) →
        test.Descends (asInt g.inside - shift Y.val Z.val) := by
  obtain ⟨F,_,_,_,A,D,d,ide⟩ := g.swap_divisor q hf mv
  have eq := ide.trans gen
  have mem : p ∈ incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) := by
    rw [gen]
    exact Ideal.subset_span (Set.mem_singleton p)
  obtain ⟨pp,z,_⟩ := mixed_tests d eq
  obtain ⟨σ,_,law⟩ := d.covariance eq pp.ne_zero mem
  obtain ⟨T,rk,rel⟩ := d.at_left big mi
  obtain ⟨a,key,desc⟩ := kernel_test rk (rel.trans eq) mem (law E).1
  refine ⟨a,key,fun Y Z dep => desc _ ?_ dep⟩
  obtain ⟨U,hu⟩ := g.ordinary_coordinates q Y
  obtain ⟨V,hv⟩ := g.ordinary_coordinates q Z
  have keep : preserved ar (g.packet U) := hu.symm ▸ Y.property.1
  have free := g.free_labels q ((rk_nonneg _).trans_eq Y.property.2) keep
  have slots : ranks (g.insidePart U Z.val) = asInt g.inside - shift Y.val Z.val := by
    rw [← hv,g.inside_slot,hu]
  rw [← slots] at dep ⊢
  exact (law L).1.weight_zero_of_depends (M := g.restriction U ar)
    (I := g.insidePart U Z.val) (w := true) pp z.last (free.comp Sum.inl Sum.inl_injective)
    (g.insidePart_keeps keep Z.property.1) (free_marked_pair (P := Z) q hu).1 dep

theorem test_outside {M : Block.Family g.outside E} (big : Cardinal.aleph0 ≤ Algebra.trdeg K E)
    (mi : AlgebraicIndependent K (values M)) :
    ∃ test : ImageTest M,
      test.image = shift H.val (action K ar r f H).val ∧
      ∀ Y Z : Fiber ar r, Depends (Equiv.sumComm _ _) false p (shift Y.val Z.val) →
        test.Descends (shift Y.val Z.val) := by
  obtain ⟨F,_,_,_,A,D,d,ide⟩ := g.swap_divisor q hf mv
  have eq := ide.trans gen
  have mem : p ∈ incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) := by
    rw [gen]
    exact Ideal.subset_span (Set.mem_singleton p)
  obtain ⟨pp,_,z⟩ := mixed_tests d eq
  obtain ⟨_,τ,law⟩ := d.covariance eq pp.ne_zero mem
  obtain ⟨T,rk,rel⟩ := d.at_right big mi
  obtain ⟨a,key,desc⟩ := image_test rk (rel.trans eq) mem (law E).2
  refine ⟨a,key,fun Y Z dep => desc _ ?_ dep⟩
  obtain ⟨U,hu⟩ := g.ordinary_coordinates q Y
  obtain ⟨V,hv⟩ := g.ordinary_coordinates q Z
  have keep : preserved ar (g.packet U) := hu.symm ▸ Y.property.1
  have free := g.free_labels q ((rk_nonneg _).trans_eq Y.property.2) keep
  have slots : ranks (g.outsidePart U Z.val) = shift Y.val Z.val := by
    rw [← hv,g.outside_slot,hu]
  rw [← slots] at dep ⊢
  exact (law L).2.weight_zero_of_depends (M := g.quotient U ar)
    (I := g.outsidePart U Z.val) (w := false) pp z.last (free.comp Sum.inr Sum.inr_injective)
    (g.outsidePart_keeps keep Z.property.1) (free_marked_pair (P := Z) q hu).2 dep

end PacketChart

end ThreePlane.Exchange
