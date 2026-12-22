module

public import Schubert.CriticalFamily

@[expose] public section

/-! # A single generic point for the intrinsic critical locus -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

variable [DecidableEq β] [DecidableEq ι]
    {e : (ι × β) ≃ Out α β ι a}

theorem turn_at_top {T : Data K α β a} {z : SFrame K α β a}
    (hz : AtFrame T z) (hs : Survives k e z) (p : Equiv.Perm (α ⊕ β)) :
    ∃ w : SFrame K α β a, AtFrame (turnTotal p T) w := by
  obtain ⟨w,hw,hwg,-⟩ := hs.rearrange_critical p
  have hi : ∀ i, Function.Injective (frame (forget w) i) := by
    rw [hw]; exact rearrange_inj p _ hz.full _
  refine ⟨w,hi,?_,?_⟩
  · change (turn p T.2.1).toSubmodule = _
    rw [turn_submodule,hz.solution,hwg]
  · have eq := rearrange_inputs p _ hz.full (fun _ => Equiv.refl _)
    rw [hz.inputs] at eq
    exact (show inputPoints (forget w) hi = _ by
      apply Eq.trans _ eq
      congr 1)

variable {k} [CharZero k] {x y : Relative.Marked k α β a}

theorem TopFrame.mem (h : TopFrame k e x) (dim : 0 < Fintype.card α + Fintype.card β) :
    x ∈ locus k α β a := by
  classical
  obtain ⟨q,hq,T,hz,hg,hs,rfl⟩ := h
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine ⟨K,inferInstance,inferInstance,T,rfl,hg,?_⟩
  exact (hg.singular_iff dim hz).mpr hs.ramified

theorem TopFrame.unique (h : TopFrame k e x) (h' : TopFrame k e y)
    (dim : 0 < Fintype.card α + Fintype.card β) : x = y := by
  classical
  obtain ⟨q,hq,T,hz,hg,hs,rfl⟩ := h
  obtain ⟨q',hq',T',hz',-,hs',rfl⟩ := h'
  have eq : q = q' := by
    let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
    let E := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q')
    let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have a₀ := hs.unique_prime.trans hs'.unique_prime.symm
    unfold canonicalFrame at a₀
    rw [entries_unflatten,entries_unflatten,Derivative.ker_genericCoords,
      Derivative.ker_genericCoords] at a₀
    exact a₀
  subst q'
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [hz.unique hz' dim (hg.lines dim hz)]


variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem TopFrame.every_chart (h : TopFrame k e x) (p : Equiv.Perm (α ⊕ β)) :
    x ⤳ turnMarked p k a x := by
  have old := h
  obtain ⟨q,hq,T,hz,hg,hs,rfl⟩ := h
  classical
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨w,hw⟩ := turn_at_top k hz hs p
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have si : Singular (turnTotal p T) :=
    mt (turn_regular p T).mp ((hg.singular_iff dim hz).mpr hs.ramified)
  obtain ⟨y,hy,hsp⟩ := top_specializes k e hk hm pos cap total hw
    ((good_turn k p T).mpr hg) si
  rw [point_turn,old.unique hy dim]
  exact hsp

include hk hm pos cap total in
theorem TopFrame.generalizes (h : TopFrame k e x) (hy : y ∈ locus k α β a) : x ⤳ y := by
  obtain ⟨K,_,_,T,rfl,hg,hs⟩ := hy
  obtain ⟨p,z,inj,sol,inp⟩ := turn_graph hk T
  have ht : AtFrame (turnTotal p T) z := ⟨inj,sol,inp⟩
  obtain ⟨w,hw,sp⟩ := top_specializes k e hk hm pos cap total ht
    ((good_turn k p T).mpr hg) (mt (turn_regular p T).mp hs)
  rw [← h.unique hw (Nat.add_pos_left hk _)] at sp
  have spec := sp.map (turnMarked p.symm k a).continuous
  rw [point_turn,turnTotal_inverse] at spec
  exact (h.every_chart hk hm pos cap total p.symm).trans spec

omit [DecidableEq β] [DecidableEq ι] in
theorem generic_of_mem {X : Type*} [TopologicalSpace X] {A : Set X} {x : X}
    (hx : x ∈ A) (h : ∀ y ∈ A, x ⤳ y) : IsGenericPoint x (closure A) :=
  Set.Subset.antisymm (closure_mono (Set.singleton_subset_iff.mpr hx))
    (closure_minimal (fun y hy => (h y hy).mem_closure) isClosed_closure)

include hk hm pos cap total in
theorem critical_generic (e : (ι × β) ≃ Out α β ι a)
    (hne : (locus k α β a).Nonempty) :
    ∃ x, TopFrame k e x ∧ x ∈ locus k α β a ∧
      IsGenericPoint x (closure (locus k α β a)) ∧
      IsGenericPoint (projection k α β a x) (closure (projection k α β a '' locus k α β a)) := by
  obtain ⟨_,K,_,_,T,rfl,hg,hs⟩ := hne
  obtain ⟨p,z,inj,sol,inp⟩ := turn_graph hk T
  have ht : AtFrame (turnTotal p T) z := ⟨inj,sol,inp⟩
  obtain ⟨x,hx,-⟩ := top_specializes k e hk hm pos cap total ht
    ((good_turn k p T).mpr hg) (mt (turn_regular p T).mp hs)
  have mem := hx.mem (Nat.add_pos_left hk _)
  have gen := fun y hy => hx.generalizes hk hm pos cap total (y:=y) hy
  refine ⟨x,hx,mem,generic_of_mem mem gen,generic_of_mem (Set.mem_image_of_mem _ mem) ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (gen y hy).map (projection k α β a).continuous

end Schubert.Divisorial
