module

public import ThreeGlobal.BranchLabelAt

/-!
# A ramified algebraic label gives generic special values on every supported projection
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]

open Branch
variable {V E : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra K V]
    [Field E] [Algebra K E] [Finite J]

open scoped IntermediateField.algebraAdjoinAdjoin
variable {y : I → L} {σ : L ≃ₐ[coordField K y] L}
    {i : V →ₐ[K] L} {ρ : V →ₐ[K] E} {l : I → V}


def Retains (b : I → MvPolynomial J K) (u : J → L) : Prop :=
  ∀ {A : Type} (s : A → J), (∀ {T F : Type} [CommRing T] [Field F] [Algebra K T]
    [Algebra K F] (j ρ : T →ₐ[K] F), Supported b j ρ s) → AlgebraicIndependent K (u ∘ s)

theorem At.projections [Infinite L] [IsAlgClosed L] (p : At y σ i ρ l)
    (hy : AlgebraicIndependent K y)
    {x : J → L} (hx : AlgebraicIndependent K x)
    (b : I → MvPolynomial J K) (base : aeval x ∘ b = y) (center : Centered i ρ x)
    {z : L} (hz : z ∈ coordField K x) (ha : IsAlgebraic (coordField K y) z)
    (ne : σ z ≠ z) :
    ∃ u : J → L, entryIdeal K (aeval u ∘ b) = entryIdeal K (ρ ∘ l) ∧ Retains b u := by
  obtain ⟨S,gen,j,hj,u,hu,P,hP,over⟩ := center
  obtain ⟨Q,_,hQ,oq,ht⟩ := refine_center i ρ l p.height
    (p.generic.symm ▸ hy) x hx b (base.trans p.generic.symm)
    (by rw [p.generic]; exact p.frac) gen j hj u hu P over
  obtain ⟨r,er⟩ := residue_embedding S Q
  have rj (v) : r (j v) = 0 ↔ ρ v = 0 := by
    change v ∈ r.ker.comap j.toRingHom ↔ v ∈ ρ.ker
    rw [er,oq]
  have ex : S.val ∘ u = x := funext hu
  have a : aeval u ∘ b = j ∘ l := by
    funext t
    apply Subtype.ext
    change S.val (aeval u (b t)) = _
    rw [← eval_comp,ex,Function.comp_apply,hj]
    exact congrFun (base.trans p.generic.symm) t
  refine ⟨r ∘ u,?_,?_⟩
  · have w : aeval (r ∘ u) ∘ b = r ∘ (j ∘ l) := by
      rw [← a]
      exact funext fun t => eval_comp u r _
    rw [w,← Function.comp_assoc]
    ext t
    change aeval ((r ∘ j) ∘ l) t = 0 ↔ aeval (ρ ∘ l) t = 0
    change aeval ((r.comp j) ∘ l) t = 0 ↔ _
    rw [eval_comp,eval_comp]
    exact rj _
  choose c hc cρ using p.lift
  let k := ((σ.restrictScalars K).toAlgHom.comp i).codRestrict S
    (fun v => by
      change σ (i v) ∈ S
      rw [← hc,← hj]
      exact (j _).property)
  have ki (v) : (k v).val = σ (i v) := rfl
  have hji : Function.Injective j := by
    intro v w e
    apply p.inj
    rw [← hj,← hj,e]
  have hki : Function.Injective k :=
    fun v w e => p.inj (σ.injective (congrArg Subtype.val e))
  have eq (v) : r (j v) = r (k v) := by
    have ek : k v = j (c v) := Subtype.ext (by rw [ki,hj,hc])
    rw [ek,← sub_eq_zero,← map_sub,← map_sub, rj,map_sub,cρ,sub_self]
  have same : j ∘ l = k ∘ l := by
    funext t
    apply Subtype.ext
    change (j (l t)).val = (k (l t)).val
    rw [hj,ki,show i (l t) = y t from congrFun p.generic t]
    exact (σ.commutes (⟨_,IntermediateField.subset_adjoin K _ ⟨t,rfl⟩⟩ : coordField K y)).symm
  have ht' : (entryIdeal K (r ∘ u)).height ≤ 1 := by
    have c : entryIdeal K (r ∘ u) = Q.comap (aeval (R := K) u).toRingHom := by
      rw [← er]
      ext w
      change aeval (r ∘ u) w = 0 ↔ r (aeval u w) = 0
      rw [eval_comp]
    rwa [c]
  obtain ⟨v,nv,hv,av⟩ := p.moved ha ne hz
  intro A s hs
  refine common_projection S j k hji hki r eq u (ex.symm ▸ hx) b
    (by rw [ex,base]; exact hy) l a same ht' v ?_ ?_ ?_ s hs
  · rwa [ex,hj]
  · rwa [ex,base,hj]
  exact fun e => nv (by rw [← ki,← e,hj])

end Residual

end ThreePlane.Exchange
