module

public import ThreeGlobal.BranchArrowDualLine

/-!
# The mixed tuple determines the full pair orbit

Matching mixed coordinates leaves a linear family of pairs. Independence
of the arrow entries and algebraicity of the two graphs imply that both
endpoints have the same polynomial relations as the generic point.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover Branch MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {n : ℕ} {r : VectorZ ι n}

namespace PacketChart
open scoped Polynomial

variable (g : PacketChart K r) {ar ar' : ι → Arrows n L}

private def seg {J : Type} (x y : J → L) : J → L[X] :=
  fun i => Polynomial.C (x i) + Polynomial.X * (Polynomial.C (y i) - Polynomial.C (x i))

private theorem seg_map {J : Type} (x y : J → L) [Algebra L E] [IsScalarTower K L E]
    (j : L[X] →ₐ[L] E) :
    j ∘ seg x y = blend (IsScalarTower.toAlgHom K L E) (j Polynomial.X) x y := by
  funext i
  simp only [Function.comp_apply, seg, map_add, map_mul, map_sub,
    Polynomial.C_eq_algebraMap, AlgHom.commutes]
  rfl

variable [Fintype ι]

theorem line_kernel (q : Problem K ar r) (q' : Problem K ar' r)
    (X Y Z : g.Graphs L) (rx : rk (g.packet X) = r)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (kx : preserved ar' (g.packet X)) (kz : preserved ar' (g.packet Z))
    (eq : g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.mixedTuple (g.parameters X ar') (g.parameters Z ar')) :
    entryIdeal K (g.pairValues g ar X Y) = entryIdeal K (g.pairValues g ar' X Z) := by
  let T := L[X]
  let F := FractionRing T
  let j := IsScalarTower.toAlgHom L T F
  let f := IsScalarTower.toAlgHom K L F
  let t := j Polynomial.X
  let a := unpack (blend f t (entries ar) (entries ar'))
  let U : g.Graphs F := fun v => (X v).map f
  let V : g.Graphs F := fun v => line ((Y v).map f) ((Z v).map f) t
  obtain ⟨hu, hv⟩ := g.pair_line f t X Y Z hx hy kx kz eq
  let x := seg (entries ar) (entries ar')
  let y := seg (Sum.elim (g.graphValues X) (g.graphValues Y))
    (Sum.elim (g.graphValues X) (g.graphValues Z))
  let w := (Polynomial.aeval (R := L) (0 : L)).restrictScalars K
  let w' := (Polynomial.aeval (R := L) (1 : L)).restrictScalars K
  have wx : w ∘ x = entries ar := by
    funext i
    change Polynomial.aeval (R := L) (0 : L) (seg _ _ i) = _
    simp [seg]
  have wx' : w' ∘ x = entries ar' := by
    funext i
    change Polynomial.aeval (R := L) (1 : L) (seg _ _ i) = _
    simp [seg]
  have wy : w ∘ Sum.elim x y = g.pairValues g ar X Y := by
    funext s
    rcases s with i | i
    · exact congrFun wx i
    change Polynomial.aeval (R := L) (0 : L) (y i) = _
    simp [y, seg, pairValues]
  have wy' : w' ∘ Sum.elim x y = g.pairValues g ar' X Z := by
    funext s
    rcases s with i | i
    · exact congrFun wx' i
    change Polynomial.aeval (R := L) (1 : L) (y i) = _
    simp [y, seg, pairValues]
  have hi : AlgebraicIndependent K (w ∘ x) := wx.symm ▸ q.free
  let b := j.restrictScalars K
  have hj : Function.Injective b := IsFractionRing.injective T F
  have bx : b ∘ x = entries a := (seg_map (K := K) _ _ j).trans (entries_unpack _).symm
  have by' : b ∘ y = Sum.elim (g.graphValues U) (g.graphValues V) := by
    have e := seg_map (K := K) (Sum.elim (g.graphValues X) (g.graphValues Y))
      (Sum.elim (g.graphValues X) (g.graphValues Z)) j
    refine e.trans ?_
    funext s
    rcases s with i | i
    · change f (g.graphValues X i) + t • (f (g.graphValues X i) - f (g.graphValues X i)) = _
      rw [sub_self, smul_zero, add_zero]
      rfl
    rfl
  have ia : AlgebraicIndependent K (entries a) :=
    bx ▸ (AlgebraicIndependent.of_comp w hi).map (f := b) hj.injOn
  have hn := (rk_nonneg _).trans_eq rx
  have ha : ∀ s, IsAlgebraic (Algebra.adjoin K (Set.range (b ∘ x))) (b (y s)) := by
    intro s
    rw [bx, show b (y s) = _ from congrFun by' s]
    rcases s with i | i
    · exact (g.generic_parameters ia hn q.zero hu).2 (.inl i)
    exact (g.generic_parameters ia hn q.zero hv).2 (.inl i)
  rw [← wy, ← wy']
  exact (specialized_kernel x y w b hj hi ha).trans
    (specialized_kernel x y w' b hj (wx'.symm ▸ q'.free) ha).symm

variable [IsAlgClosed L]

theorem full_kernel (q : Problem K ar r)
    (A B C D : g.Graphs L)
    (ha : preserved ar (g.packet A)) (hb : preserved ar (g.packet B))
    (hc : preserved ar (g.packet C)) (hd : preserved ar (g.packet D))
    (rc : rk (g.packet C) = r)
    (e : entryIdeal K (g.mixedTuple (g.parameters A ar) (g.parameters B ar)) =
      entryIdeal K (g.mixedTuple (g.parameters C ar) (g.parameters D ar))) :
    entryIdeal K (g.pairValues g ar A B) = entryIdeal K (g.pairValues g ar C D) := by
  obtain ⟨σ, hσ⟩ := Moving.move_tuple_of_ker e
  let f := σ.toAlgHom
  let a := unpack (f ∘ entries ar)
  have ea : f ∘ entries ar = entries a := (entries_unpack _).symm
  have qa : Problem K a r :=
    ⟨ea ▸ q.free.map (f := f) f.injective.injOn, q.zero⟩
  let F (U : g.Graphs L) : g.Graphs L := fun v => (U v).map f
  have hF (U : g.Graphs L) : f ∘ g.parameters U ar = g.parameters (F U) a :=
    g.ringParameters_map U (entries ar) f ea
  have keep (U : g.Graphs L) (h : preserved ar (g.packet U)) : preserved a (g.packet (F U)) := by
    apply g.keep_of_recover
    rw [← hF, g.recover_map, g.recover_parameters h, ea]
  have hC : F A = C := by
    funext v
    exact Matrix.ext fun i j => hσ (.inl ⟨v,i,j⟩)
  have m : f ∘ g.mixedTuple (g.parameters A ar) (g.parameters B ar) =
      g.mixedTuple (g.parameters C ar) (g.parameters D ar) := funext hσ
  rw [g.mixed_map, hF, hF, hC] at m
  have ev : f ∘ g.pairValues g ar A B = g.pairValues g a (F A) (F B) := by
    funext i
    rcases i with j | j | j
    · exact congrFun ea j
    · rfl
    rfl
  have h := keep A ha
  rw [hC] at ev h
  rw [← entryIdeal_map _ f, ev]
  exact g.line_kernel qa q C (F B) D rc h (keep B hb) hc hd m

end PacketChart

end ThreePlane.Exchange
