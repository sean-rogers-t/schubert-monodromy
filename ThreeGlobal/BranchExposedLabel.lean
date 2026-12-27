module

public import ThreeGlobal.BranchExposedFree

/-!
# A marked algebraic label is rational on the two cuts
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch Block Obstruction ThreePlane.Cover Residual

variable (g : PacketChart K t) {ar : ι → Arrows n L} {X : g.Graphs L}
    {T : Fiber ar t} {P : Fiber ar r}


variable {i j : VectorZ ι n} (a : Chart K g.inside i) (b : Chart K g.outside j)
    (x : a.Slot → L) (y : b.Slot → L)
    (F : VertexMaps (b.size true) (a.size false) L)


theorem fixed_mark_of_cut
    (hm : a.outer x = g.restriction X ar) (hn : b.outer y = g.quotient X ar)
    (lift : a.LiftEquation b x y (g.extensionBlock X ar) F)
    (σ : L ≃ₐ[K] L) (fs : ∀ k, σ (g.cutTuple a b x y F X ar k) = g.cutTuple a b x y F X ar k) :
    σ ∘ g.parameters X ar = g.parameters X ar := by
  have z : σ.toAlgHom ∘ a.pairParameters b x y (g.extensionBlock X ar) F =
      a.pairParameters b x y (g.extensionBlock X ar) F := by
    funext k
    rcases k with k|k
    · rcases k with k|k
      · exact fs (.inl (.inl k))
      exact fs (.inl (.inr k))
    exact fs (.inr (.inl k))
  have m : σ.toAlgHom ∘ g.sides X ar = g.sides X ar := by
    rw [← g.cutTuple_recover a b x y F hm hn lift,a.pairRecover_map,z]
  funext k
  obtain ⟨k,rfl⟩ := g.sideEquiv.surjective k
  have he := congrFun (g.marks X ar) k
  change Sum.elim _ _ k = g.parameters X ar (g.sideEquiv k) at he
  rw [Function.comp_apply,← he]
  rcases k with k|k
  · exact congrFun m k
  exact fs (.inr (.inr k))

theorem label_on_cuts [CharZero K] [IsAlgClosed L]
    (hx : g.packet X = T.val)
    (hm : a.outer x = g.restriction X ar) (hn : b.outer y = g.quotient X ar)
    (lift : a.LiftEquation b x y (g.extensionBlock X ar) F)
    (holds : ∀ σ : L ≃ₐ[K] L, (∀ v, (X v).map σ = X v) →
        (∀ k, σ (x k) = x k) → (∀ k, σ (y k) = y k) →
        (∀ v, (F v).map σ = F v) → ∀ v, conjugatePlane σ (P.val v) = P.val v)
    (free : AlgebraicIndependent K (g.cutTuple a b x y F X ar))
    {z : L} (hz : IsAlgebraic (coordField K (g.labels X ar)) z)
    (label : ∀ f : fixing K ar, action K ar t f T = T → action K ar r f P = P → f.val z = z) :
    z ∈ coordField K (Sum.elim x y) := by
  let w := g.cutTuple a b x y F X ar
  apply rational_projection free _ _ hz
  · intro k
    have he : g.labels X ar =
        MvPolynomial.aeval (Sum.elim x y) ∘ product a.polynomials b.polynomials := by
      rw [product_eval,a.eval_outer,b.eval_outer]
      change _ = Sum.elim (values (a.outer x)) (values (b.outer y))
      rw [hm,hn]
      rfl
    rw [he]
    let D := coordField K (Sum.elim x y)
    have ev := eval_comp (fieldEntries K (Sum.elim x y)) D.val
      (product a.polynomials b.polynomials k)
    rw [Function.comp_apply,show Sum.elim x y = D.val ∘ fieldEntries K (Sum.elim x y) from rfl,ev]
    exact (show D.val (MvPolynomial.aeval (fieldEntries K (Sum.elim x y))
      (product a.polynomials b.polynomials k)) ∈ D from Subtype.property _)
  apply mem_coord_of_fixed
  intro σ fs
  have e := g.fixed_mark_of_cut a b x y F hm hn lift σ fs
  have key : preserved ar (g.packet X) := hx.symm ▸ T.property.1
  have c : σ.toAlgHom ∘ entries ar = entries ar := by
    rw [← g.recover_parameters key,← g.recover_map]
    exact congrArg g.recover e
  let f : fixing K ar := ⟨σ,fun k => congrFun c k⟩
  apply label f
  · apply Subtype.ext
    rw [action_val,← hx]
    funext v
    change conjugatePlane σ (g.packet (g.graphs (g.parameters X ar)) v) = _
    rw [g.packet_map,e]
    rfl
  apply Subtype.ext
  exact funext (holds σ (fun v => Matrix.ext fun i j => fs (.inr (.inr ⟨v,i,j⟩)))
    (fun k => fs (.inl (.inl k))) (fun k => fs (.inl (.inr k)))
    (fun v => Matrix.ext fun i j => fs (.inr (.inl (.inl ⟨v,i,j⟩)))))

end PacketChart

end ThreePlane.Exchange
