module

public import ThreeGlobal.BranchGradientChart
public import ThreeGlobal.BranchGradientPoly

/-!
# Derivative of the intrinsic branch equation

The gradient is determined up to scale by the common critical
hyperplane. In particular the derivative vanishes on changes of the
restriction killing the marked intersection, and on quotient changes
with image in the corresponding marked quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n E}


open Branch.Incidence

variable [CharZero K] [Fintype ι]

namespace Branch

theorem attained_between (ht : (entryIdeal K (entries ar)).height = 1)
    {H P : Packet ι n E} (hh : preserved ar H) (hp : preserved ar P)
    (cp : attained ar P ≠ ⊤) {N : Motions ι n E}
    (hn : ∀ b, N b ∈ stable ((H ⊓ P) (armSource b)) ((H ⊔ P) (armTarget b))) :
    N ∈ attained ar H := by
  have h (b) : N b ∈ stable (H (armSource b)) (H (armTarget b)) ⊔
      stable (P (armSource b)) (P (armTarget b)) := by
    rw [stable_sup]
    exact hn b
  choose U hU V hV e using fun b => Submodule.mem_sup.mp (h b)
  have v : V ∈ attained ar P := (mem_attained _).mpr ⟨0,fun b => by
    simpa only [deltaAt,Pi.zero_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero] using hV b⟩
  have u : U ∈ attained ar H := (mem_attained _).mpr ⟨0,fun b => by
    simpa only [deltaAt,Pi.zero_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero] using hU b⟩
  rw [← show U + V = N from funext e]
  exact (attained ar H).add_mem u (common_image ht hp hh cp v)

end Branch

namespace PacketChart

variable (g : PacketChart K r) {P : g.Graphs E} {b : VectorZ ι n}
    {p : MvPolynomial (Index g.inside ⊕ Index g.outside) K}

theorem gradient_test (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet P)) (hf : Fold ar (g.packet P))
    (d : g.DivisorAt P ar b) (hp : entryIdeal K (g.labels P ar) = Ideal.span {p})
    {M : VertexMaps g.inside g.outside E} (ne : M ≠ 0)
    (hm : Intertwines (g.restriction P ar) (g.quotient P ar) M)
    {Y : Block.Family g.inside E} {T : Block.Family g.outside E} {N : Motions ι n E}
    (e : ∀ a, g.proj P (armTarget a) * (N a * g.inc P (armSource a)) =
      M (armTarget a) * Y a - T a * M (armSource a)) :
    gradient (g.labels P ar) p (Sum.elim (values Y) (values T)) = 0 ↔
      N ∈ attained ar (g.packet P) := by
  rw [gradient_iff (x := g.labels P ar) d.divisor.height hp]
  exact g.diagonal_derivative ht h hf d.divisor.height ne hm e

theorem gradient_vanish (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar (g.packet P)) (hf : Fold ar (g.packet P))
    (d : g.DivisorAt P ar b) (hp : entryIdeal K (g.labels P ar) = Ideal.span {p})
    {Q : Packet ι n E} (hq : preserved ar Q) (cq : attained ar Q ≠ ⊤)
    {Y : Block.Family g.inside E} {T : Block.Family g.outside E}
    (hy : ∀ a x, g.inc P (armSource a) *ᵥ x ∈ Q (armSource a) → Y a *ᵥ x = 0)
    (ht' : ∀ a x, T a *ᵥ x ∈ (Q (armTarget a)).map (g.proj P (armTarget a)).mulVecLin) :
    gradient (g.labels P ar) p (Sum.elim (values Y) (values T)) = 0 := by
  obtain ⟨M,ne,hm,_,_⟩ := d.divisor.line
  choose S hs using g.proj_section P
  let N : Motions ι n E := fun a => S (armTarget a) *
    (M (armTarget a) * Y a - T a * M (armSource a)) * g.graphRead E (armSource a)
  have eq (a) : g.proj P (armTarget a) * (N a * g.inc P (armSource a)) =
      M (armTarget a) * Y a - T a * M (armSource a) := by
    rw [show N a = _ from rfl,Matrix.mul_assoc _ (g.graphRead _ _),g.graph_left,Matrix.mul_one,
      ← Matrix.mul_assoc,hs,Matrix.one_mul]
  apply (g.gradient_test ht h hf d hp ne hm eq).mpr
  apply attained_between ht h.keep hq cq
  intro a x hx
  obtain ⟨u,eu⟩ := (g.inc_range P _).symm ▸ (show x ∈ g.packet P (armSource a) from hx.1)
  change g.inc P (armSource a) *ᵥ u = x at eu
  have h0 := hy a u (eu.symm ▸ hx.2)
  obtain ⟨w,hw,ew⟩ := ht' a (M (armSource a) *ᵥ u)
  have mem : N a *ᵥ x + w ∈ g.packet P (armTarget a) := by
    rw [← g.proj_kernel,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_add,← eu,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,eq,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,h0,Matrix.mulVec_zero,zero_sub]
    rw [← ew,Matrix.mulVecLin_apply,neg_add_cancel]
  exact Submodule.mem_sup.mpr ⟨_,mem,-w,(Q _).neg_mem hw,by abel⟩

end PacketChart

namespace Branch.Duo

variable {L R : Type} [Field L] [CommRing R] [Algebra K L] [Algebra K R]
    {a : ι → Arrows n L} {f : fixing K a}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber a r}
    [IsAlgClosed L] [IsAlgClosed E]

theorem rank_gradient (d : Duo f j ρ X) (q : Problem K a r) (moved : action K a r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries a) (ey : ρ ∘ x = entries ar)
    (ht : (entryIdeal K (entries ar)).height = 1) :
    let P := fun v => (d.U v).map ρ
    let b := shift X.val (action K a r f X).val
    ∃ p : MvPolynomial (Index d.g.inside ⊕ Index d.g.outside) K, Prime p ∧
      incidenceIdeal K d.g.inside d.g.outside b = Ideal.span {p} ∧
      (∃ i, MvPolynomial.aeval (d.g.labels P ar) (MvPolynomial.pderiv (.inl i) p) ≠ 0) ∧
      (∃ i, MvPolynomial.aeval (d.g.labels P ar) (MvPolynomial.pderiv (.inr i) p) ≠ 0) ∧
      ∀ Q : Packet ι n E, preserved ar Q → attained ar Q ≠ ⊤ →
      ∀ Y : Block.Family d.g.inside E, ∀ T : Block.Family d.g.outside E,
      (∀ a x, d.g.inc P (armSource a) *ᵥ x ∈ Q (armSource a) → Y a *ᵥ x = 0) →
      (∀ a x, T a *ᵥ x ∈ (Q (armTarget a)).map (d.g.proj P (armTarget a)).mulVecLin) →
      gradient (d.g.labels P ar) p (Sum.elim (values Y) (values T)) = 0 := by
  have : IsDomain R := Function.Injective.isDomain j hj
  obtain ⟨h,e⟩ := d.rank_incidence q moved hj i x ex ey ht
  obtain ⟨u,_,v⟩ := d.fold q moved hj i x ex ey ht
  obtain ⟨p,hp,gen,⟨l,hl⟩,⟨s,hs⟩⟩ := h.divisor.equation
  refine ⟨p,hp,e.symm.trans gen,⟨l,partial_ne gen hl⟩,⟨s,partial_ne gen hs⟩,
    fun _ hq cq _ _ hy ht' => ?_⟩
  exact d.g.gradient_vanish ht u v h gen hq cq hy ht'

end Branch.Duo

end ThreePlane.Exchange
