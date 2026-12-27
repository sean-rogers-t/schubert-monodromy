module

public import ThreeGlobal.BranchIncidencePath
public import ThreeGlobal.BranchMixField

/-!
# Equations of the rank incidence

The free pair has no intertwiner. Along a polynomial path with a
nonzero generic intertwiner, the generic entries must therefore already
be dependent. If one endpoint has height one, every relation on it
holds on the whole path, hence on the other endpoint.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.Incidence

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Obstruction Block

variable {K E L F R S ι : Type} [Field K] [Field E] [Field L] [Field F]
    [CommRing R] [CommRing S] [Algebra K E] [Algebra K L] [Algebra K F] [Algebra K R]
    {n : ℕ} {h z : ArmVertex ι n → ℕ}

theorem tuple_map (f : R →+* S) (H : Family h R) (Z : Family z R) :
    f ∘ Sum.elim (values H) (values Z) =
      Sum.elim (values (fun e => (H e).map f)) (values (fun e => (Z e).map f)) := by
  funext t
  cases t <;> rfl

theorem specialize {I : Type} [Finite I] (x : I → R)
    (j : R →ₐ[K] F) (hj : Function.Injective j) (p q : R →ₐ[K] E)
    (dep : ¬AlgebraicIndependent K (j ∘ x)) (ht : (entryIdeal K (p ∘ x)).height ≤ 1) :
    entryIdeal K (p ∘ x) ≤ entryIdeal K (q ∘ x) := by
  rw [← kernel_of_dependent j hj p x dep ht]
  intro a ha
  change MvPolynomial.aeval (j ∘ x) a = 0 at ha
  change MvPolynomial.aeval (q ∘ x) a = 0
  rw [Function.comp_def,← MvPolynomial.comp_aeval_apply x j a,map_eq_zero_iff j hj] at ha
  rw [Function.comp_def,← MvPolynomial.comp_aeval_apply x q a,ha,map_zero]

variable [Fintype ι]
    {U : Family h L} {W : Family z L} {H H' : Family h E} {Z Z' : Family z E}

theorem dependent (ind : AlgebraicIndependent K (Sum.elim (values U) (values W)))
    (perp : Perp U W) {M : VertexMaps h z E} (ne : M ≠ 0) (hm : Intertwines H Z M) :
    ¬AlgebraicIndependent K (Sum.elim (values H) (values Z)) := by
  intro hyp
  have p : Perp H Z := perp.of_ideal ((algebraicIndependent_iff_ker_eq_bot.mp hyp).trans
    (algebraicIndependent_iff_ker_eq_bot.mp ind).symm)
  exact ne ((perp_iff.mp p).1 M hm)

theorem kernel_le (ind : AlgebraicIndependent K (Sum.elim (values U) (values W)))
    (perp : Perp U W) (ht : (entryIdeal K (Sum.elim (values H) (values Z))).height ≤ 1)
    {M N : VertexMaps h z E} (ne : M ≠ 0) (hm : Intertwines H Z M)
    (hn : Intertwines H' Z' N) (rk : ∀ v, (M v).rank = (N v).rank) :
    entryIdeal K (Sum.elim (values H) (values Z)) ≤
      entryIdeal K (Sum.elim (values H') (values Z')) := by
  choose A B ha hb eq using fun v => align (M v) (N v) (rk v)
  let x := Sum.elim (values (path A B H H')) (values (path B A Z Z'))
  let p := (Polynomial.aeval (R := E) (0 : E)).restrictScalars K
  let q := (Polynomial.aeval (R := E) (1 : E)).restrictScalars K
  let F := FractionRing (Polynomial E)
  let j := IsScalarTower.toAlgHom K (Polynomial E) F
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have e : p ∘ x = Sum.elim (values H) (values Z) := by
    change (Polynomial.aeval (R := E) (0 : E)).toRingHom ∘ x = _
    rw [show x = _ from rfl,tuple_map,path_zero,path_zero]
  have e' : q ∘ x = Sum.elim (values H') (values Z') := by
    change (Polynomial.aeval (R := E) (1 : E)).toRingHom ∘ x = _
    rw [show x = _ from rfl,tuple_map,path_one ha hb,path_one hb ha]
  rw [← e,← e']
  apply specialize x j hj p q _ (by rw [e]; exact ht)
  change ¬AlgebraicIndependent K (j.toRingHom ∘ x)
  rw [show x = _ from rfl,tuple_map]
  obtain ⟨Y,ny,hy⟩ := path_intertwiner j.toRingHom hj ha hb eq ne hm hn
  exact dependent ind perp ny hy

end ThreePlane.Exchange.Branch.Incidence
