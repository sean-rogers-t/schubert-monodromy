module

public import ThreeGlobal.RealizeLabelAction
public import ThreeGlobal.RealizeInduction

/-!
# Combining the inner and outer permutation actions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

open Letters Spread Equiv Wreath

variable {N j : ℕ} {a : ι → Fin k → ℕ} {g : Frames L ι n N}
  {x : Raw N → E} {w : Aux n N → E} {z : Address ι n N → E}
  {y : ShortValues L ι n N j} [Algebra E L]
  {o : Level N j ≃ Outer g j} {e : ∀ i, Geo K n m a ≃ Inner g a m j (o i)}
  {v : Geo K (n+(N+N)) (width m N j) (parts a m N j) ≃
    ↥(solutions g (parts a m N j) (width m N j))}

abbrev combined (K : Type) [Field K] (n m N j : ℕ) (a : ι → Fin k → ℕ) :=
  geometricAction K (n+(N+N)) (width m N j) (parts a m N j)

abbrev Packed (L : Type) [Field L] [Algebra E L] (x : Raw N → E) (w : Aux n N → E)
    (z : Address ι n N → E) (y : ShortValues L ι n N j) :=
  pack (mapped L x) (mapped L w) (mapped L z) y

theorem assemble [Fintype ι] (s : Shape a n m) (le : j ≤ N)
    (total : ArrayAction K (Packed L x w z y) (parts a m N j) (width m N j) g v)
    (out : LabelAction K (Packed L x w z y) o)
    (inn : Bundle K E o a m y e)
    {A : Level N j → Space E n N} (eqA : ∀ i, planeOver (algebraMap E L) (A i) = (o i).val) :
    ∃ b, Wrap (combined K n m N j a) (subsetAction (Fin N) j) (geometricAction K n m a) b := by
  let t : Level N j × Geo K n m a ≃ ↥(solutions g (parts a m N j) (width m N j)) :=
    ((sigmaEquivProd _ _).symm.trans (sigmaCongr o e)).trans (inn.regular.equiv s le)
  let b := v.trans t.symm
  have value (i P) : (v (b.symm (i,P))).val = (o i).val ⊔ (e i P).val := by
    change (v (v.symm (t (i,P)))).val = _
    rw [v.apply_symm_apply]
    rfl
  have move (τ : L ≃ₐ[K] L) (σ : GalCell K (Fin 4 ⊕ ι) (n+(N+N)))
      (p : Perm (Fin N)) (r : Level N j → GalCell K ι n)
      (ht : ∀ P, (v (combined K n m N j a σ P)).val = conjugatePlane τ (v P).val)
      (ho : ∀ i, conjugatePlane τ (o i).val = (o (subsetAction (Fin N) j p i)).val)
      (hi : ∀ i P, (e (subsetAction (Fin N) j p i) (geometricAction K n m a (r i) P)).val =
        conjugatePlane τ (e i P).val) :
      Coord (combined K n m N j a) (subsetAction (Fin N) j) (geometricAction K n m a) b σ p r := by
    intro i P
    apply b.eq_symm_apply.mp
    apply v.injective
    apply Subtype.ext
    rw [ht,value,value,conjugate_sup,ho,hi]
  have cover (τ : L ≃ₐ[K] L) (σ) (p)
      (fix : Fixes τ (Packed L x w z y))
      (ht : ∀ P, (v (combined K n m N j a σ P)).val = conjugatePlane τ (v P).val)
      (ho : ∀ i, conjugatePlane τ (o i).val = (o (subsetAction (Fin N) j p i)).val) :
      ∃ r, Coord (combined K n m N j a) (subsetAction (Fin N) j)
        (geometricAction K n m a) b σ p r := by
    choose r hr using fun i =>
      inn.transport τ (unpack_fix fix).1 (out.stable τ fix) i _ (ho i)
    exact ⟨r,move τ σ p r ht ho hr⟩
  refine ⟨b,wrap_of_vertical (fun σ => ?_) (fun p => ?_) (fun r => ?_)⟩
  · obtain ⟨τ,fix,ht⟩ := total.lift σ
    obtain ⟨p,ho⟩ := out.upper τ fix
    exact ⟨p,cover τ σ p fix ht ho⟩
  · obtain ⟨τ,fix,ho⟩ := out.lifts p
    obtain ⟨σ,ht⟩ := total.descend τ fix
    exact ⟨σ,cover τ σ p fix ht ho⟩
  obtain ⟨τ,hc,hy,hi⟩ := inn.vertical r
  have fix : Fixes τ (Packed L x w z y) :=
    fix_pack (fun i => hc (x i)) (fun i => hc (w i)) (fun i => hc (z i)) hy
  obtain ⟨σ,ht⟩ := total.descend τ fix
  refine ⟨σ,move τ σ 1 r ht ?_ ?_⟩
  · intro i
    rw [map_one,Perm.one_apply,← eqA,conjugate_over _ _ τ hc]
  rw [map_one]
  exact hi

end ThreePlane.Exchange.Realize
