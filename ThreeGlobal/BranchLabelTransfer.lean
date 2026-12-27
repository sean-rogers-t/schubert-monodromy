module

public import ThreeGlobal.BranchLabelProjections
public import ThreeGlobal.BranchLabelPerp
public import ThreeGlobal.BranchLabelIntegral

/-!
# From a moved label to inertia preserving the marked Jacobian
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


open Obstruction
variable [Fintype ι] {d' : ArmVertex ι n → ℕ} {r' : VectorZ ι n}
    (h : Chart K d' r') [IsAlgClosed L]
    {x u : g.Slot ⊕ h.Slot → L}

theorem retains_perp (e : g.Orthogonal h) (ind : AlgebraicIndependent K x)
    (ret : Retains (product g.polynomials h.polynomials) u)
    (p : Perp (g.outer (x ∘ Sum.inl)) (h.outer (x ∘ Sum.inr))) :
    Perp (g.outer (u ∘ Sum.inl)) (h.outer (u ∘ Sum.inr)) := by
  rw [g.test h _ _ e] at p ⊢
  intro a b
  apply (p a b).joint (g.two_generic h ind a b)
  change AlgebraicIndependent K (g.two h u a b)
  rw [two_eq]
  exact ret _ (fun j ρ => (g.supported j ρ a).prod (h.supported j ρ b))

variable [CharZero K]
    {M : Family d L} {N : Family d' L}
    {A : Subspaces d L} {B : Subspaces d' L} {z : L}

def Exposed (K : Type) [Field K] [Algebra K L]
    (M : Family d L) (N : Family d' L) (A : Subspaces d L) (B : Subspaces d' L)
    (z : L) : Prop :=
  ∀ (g : Chart K d (ranks A)) (x : g.Slot → L)
    (h : Chart K d' (ranks B)) (y : h.Slot → L),
    g.outer x = M → (∀ v, (g.gauge v).plane (g.gr x v) = A v) →
    h.outer y = N → (∀ v, (h.gauge v).plane (h.gr y v) = B v) →
    AlgebraicIndependent K (Sum.elim x y) ∧ z ∈ coordField K (Sum.elim x y) ∧
      g.Orthogonal h

open scoped IntermediateField.algebraAdjoinAdjoin

theorem inertia_perp
    (hy : AlgebraicIndependent K (Sum.elim (values M) (values N)))
    (s : keeps M A) (t : keeps N B) (p : Perp M N)
    (e : Exposed K M N A B z)
    (alg : IsAlgebraic (coordField K (Sum.elim (values M) (values N))) z)
    {σ : L ≃ₐ[coordField K (Sum.elim (values M) (values N))] L}
    (hi : σ ∈ inertia K (Sum.elim (values M) (values N))) (ne : σ z ≠ z) :
    ∃ (C : Family d L) (D : Family d' L),
      σ ∈ inertiaAt K (Sum.elim (values M) (values N)) (Sum.elim (values C) (values D)) ∧
      Perp C D := by
  obtain ⟨V,_,_,_,_,E,_,_,j,ρ,l,q⟩ := exists_at hi
  let : IsLocalHom ρ := q.localHom
  let : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨g,x,h,y,hM,ha,hN,hb,c⟩ := integral_charts j q.inj ρ s
    (fun a => ⟨_,congrFun q.generic (.inl a)⟩) t (fun b => ⟨_,congrFun q.generic (.inr b)⟩)
  obtain ⟨ind,hz,orth⟩ := e g x h y hM ha hN hb
  have eq : aeval (Sum.elim x y) ∘ product g.polynomials h.polynomials =
      Sum.elim (values M) (values N) := by
    rw [product_eval,g.eval_outer,h.eval_outer]
    change Sum.elim (values (g.outer x)) (values (h.outer y)) = _
    rw [hM,hN]
  obtain ⟨f,w,P,hf,hw,hP,over⟩ := c
  obtain ⟨u,hu,r⟩ := q.projections hy ind _ eq
    ⟨_,le_rfl,f,hf,w,hw,P,hP,over⟩ hz alg ne
  refine ⟨_,_,?_,g.retains_perp h orth ind r ?_⟩
  · rw [product_eval,g.eval_outer,h.eval_outer] at hu
    rw [inertiaAt_congr hu]
    exact inertiaAt_of_model hy j q.inj q.compares ρ l q.generic q.height q.lift
  · change Perp (g.outer x) (h.outer y)
    rwa [hM,hN]

end Block.Chart

end ThreePlane.Exchange
