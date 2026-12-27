module

public import ThreeGlobal.BranchMixChart
public import ThreeGlobal.BranchMixField

/-!
# Simultaneous transport of two subspaces over a divisor of arrows

Each dominating balanced incidence has as many parameters as arrows.
At a dependent tuple of height one all the parameters are algebraic
over the arrows. The two systems of graphs can therefore be transported
together, even if the two packets have different ranks.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}
    {ar b : ι → Arrows n L} {a : ι → Arrows n E}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E}

open MvPolynomial

variable [Fintype ι]

theorem graph_algebraic (g : PacketChart K r) (U : g.Graphs L)
    (hp : preserved b (g.packet U)) (hr : rk (g.packet U) = r)
    (he : euler r (dims ι n - r) = 0)
    (z : g.Slot → E) (free : AlgebraicIndependent K (g.recover z))
    (dep : ¬AlgebraicIndependent K (entries b))
    (ht : (entryIdeal K (entries b)).height = 1) :
    ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range (entries b))) (g.parameters U b k) := by
  have eq := (g.polyRecover_eval (g.parameters U b)).trans (g.recover_parameters hp)
  have hn : ¬AlgebraicIndependent K (g.parameters U b) := by
    intro hi
    apply dep
    apply algebraicIndependent_iff.mpr
    intro p h
    have e : aeval g.polyRecover p = 0 := by
      apply algebraicIndependent_iff.mp hi
      rw [comp_aeval_apply]
      exact (congrArg (fun v => aeval v p) eq).trans h
    apply algebraicIndependent_iff.mp free
    have w := congrArg (aeval z) e
    rw [map_zero,comp_aeval_apply] at w
    exact (congrArg (fun v => aeval v p) (g.polyRecover_eval z).symm).trans w
  have card := g.card_slot ((rk_nonneg _).trans_eq hr)
  rw [he,add_zero] at card
  have h := height_parameters g.polyRecover (g.parameters U b) (Int.ofNat_injective card)
    (by rw [eq]; exact ht) hn
  rw [eq] at h
  exact h.2

theorem integral_image_algebraic [CharZero K]
    (q : Problem K ar r) (X : Fiber ar r)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries b)
    (dep : ¬AlgebraicIndependent K (entries b)) (ht : (entryIdeal K (entries b)).height = 1)
    (P : Changes ι n R) (hp : ∀ v, P v * P v = P v)
    (p : preserved b (imageAt P j)) (rp : rk (imageAt P j) = r) :
    ∃ (g : PacketChart K r) (U : g.Graphs R),
      g.evalAt U j = imageAt P j ∧ g.evalAt U ρ = imageAt P ρ ∧
      ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j (g.ringParameters U x k)) := by
  obtain ⟨g,U,z,e,f,free⟩ := chart_imageAt q X j hj ρ i P hp rp
  refine ⟨g,U,e,f,?_⟩
  have alg := graph_algebraic g (fun v => (U v).map j) (show preserved b (g.evalAt U j) from e.symm ▸ p)
    ((congrArg rk e).trans rp) q.zero z free dep ht
  intro k
  rw [ex,show j (g.ringParameters U x k) = _ from congrFun (g.ringParameters_map U x j ex) k]
  exact alg k

omit [Fintype ι] in
theorem transport_image {g : PacketChart K r} {U : g.Graphs R} (l : L →ₐ[K] E)
    (P : Changes ι n R) (e : g.evalAt U j = imageAt P j) (f : g.evalAt U ρ = imageAt P ρ)
    (x : Entry ι n → R) (h : ∀ k, l (j (g.ringParameters U x k)) = ρ (g.ringParameters U x k)) :
    ∀ v, fieldImage l (imageAt P j v) = imageAt P ρ v := by
  intro v
  rw [← e,← f]
  have eq : ((U v).map j).map l = (U v).map ρ :=
    Matrix.ext fun s t => h (.inl ⟨v,s,t⟩)
  rw [PacketChart.evalAt,PacketChart.evalAt,PacketChart.packet,PacketChart.packet,← eq,
    (g.gauge v).plane_map _ l]
  rfl

theorem mix_transport [CharZero K] [IsAlgClosed E]
    (q : Problem K ar r) (s : Problem K ar t) (X : Fiber ar r) (Y : Fiber ar t)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries b) (ey : ρ ∘ x = entries a)
    (dep : ¬AlgebraicIndependent K (entries b)) (ht : (entryIdeal K (entries a)).height = 1)
    (P Q : Changes ι n R) (hp : ∀ v, P v * P v = P v) (hq : ∀ v, Q v * Q v = Q v)
    (p : preserved b (imageAt P j)) (u : preserved b (imageAt Q j))
    (rp : rk (imageAt P j) = r) (rq : rk (imageAt Q j) = t) :
    ∃ l : L →ₐ[K] E, l ∘ entries b = entries a ∧
      (∀ v, fieldImage l (imageAt P j v) = imageAt P ρ v) ∧
      ∀ v, fieldImage l (imageAt Q j v) = imageAt Q ρ v := by
  have ker := kernel_of_dependent j hj ρ x (by rw [ex]; exact dep) (by rw [ey,ht])
  have ht' : (entryIdeal K (entries b)).height = 1 := by rw [← ex,ker,ey,ht]
  obtain ⟨g,U,e,f,hU⟩ := integral_image_algebraic q X j hj ρ i x ex dep ht' P hp p rp
  obtain ⟨h,V,c,d,hV⟩ := integral_image_algebraic s Y j hj ρ i x ex dep ht' Q hq u rq
  let y := Sum.elim x (Sum.elim (g.ringParameters U x) (h.ringParameters V x))
  have alg (k) : IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j (y k)) := by
    rcases k with k | k | k
    · exact isAlgebraic_algebraMap (A := L)
        (⟨j (x k),Algebra.subset_adjoin (Set.mem_range_self k)⟩ :
          Algebra.adjoin K (Set.range (j ∘ x)))
    · exact hU k
    exact hV k
  obtain ⟨l,hl⟩ := transport_algebraic j hj ρ i x ker y alg
  refine ⟨l,?_,transport_image l _ e f x (fun k => hl (.inr (.inl k))),
    transport_image l _ c d x (fun k => hl (.inr (.inr k)))⟩
  rw [← ex,← ey]
  exact funext fun k => hl (.inl k)

end ThreePlane.Exchange.Branch
