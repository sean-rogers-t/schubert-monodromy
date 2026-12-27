module

public import ThreeGlobal.ProfileTransfer
public import ThreeGlobal.ProfileArrowGeneric

/-!
# From pairs of geometric solutions to pairs of free-arm subrepresentations

The same field and the same independent bases work for every solution.
This simultaneous construction will also let us compare two profiles
meeting at one plane.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile
open AlgebraicGeometry CategoryTheory MvPolynomial Schubert.Descent Module
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place

variable {K L E ι : Type} [Field K] [Field L] [Field E]
    [CharZero K] [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

section Framed

variable [Algebra K L] [IsAlgClosed L] {x : ↥(strictIndices ι n) → L}

omit [CharZero K] in
theorem plane_at_flags (s : Shape a n m) (P : ↥(solutions (cellFrame (cellOver L x)) a m)) :
    ∃ p : Plane L (Fin n) (Fin 0) m, Grass.raw p = P.val ∧
      RowCuts (baseRows (universalRows K n a m) (aeval (R := K) x).toRingHom) (Grass.raw p) := by
  obtain ⟨p, hp⟩ := (Grass.raw_iff L s.size P.val).mpr
    ⟨P.val.exists_isCompl,fun f => by rw [fiber_self]; exact P.property.1⟩
  refine ⟨p,hp,?_⟩
  rw [hp]
  exact (rowCuts_field_iff (rowSpans_aeval x a m) P.property.1).mpr P.property

theorem make_pair (s : Shape a n m) (hi : AlgebraicIndependent K x)
    (Z : Bases ι n L) (P Q : ↥(solutions (cellFrame (cellOver L x)) a m)) :
    ∃ z : ChainPair (heights s) k L, z.ar = arms x Z ∧ z.H = P.val ∧ z.P = Q.val ∧
      code z = expandMarks s (ordinary (cellFrame (cellOver L x)) a m P.val Q.val) := by
  obtain ⟨p,hp,cp⟩ := plane_at_flags (K := K) s P
  obtain ⟨q,hq,cq⟩ := plane_at_flags (K := K) s Q
  have ep := independent_exact s hi p cp
  have eq := independent_exact s hi q cq
  rw [hp] at ep
  rw [hq] at eq
  let u : PlaneLifts a m x P.val Q.val (AlgHom.id K L) :=
    ⟨x,p,q,rfl,cp,cq,(congrArg Grass.raw (mapPlane_id p)).trans hp,
      (congrArg Grass.raw (mapPlane_id q)).trans hq⟩
  obtain ⟨z,h⟩ := matches_exists s ep eq u Z
  exact ⟨z,h.arrows,h.left.trans hp,h.right.trans hq,code_eq_expand_ordinary ep eq h⟩

end Framed

section Generic

variable [Algebra K L] {x : ↥(strictIndices ι n) → L}

omit [CharZero K] [Fintype ι] in
theorem extend_frames (hi : AlgebraicIndependent K x) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra K B) (_ : IsAlgClosed B)
      (f : L →ₐ[K] B) (Z : Bases ι n B),
      AlgebraicIndependent K (f.toRingHom ∘ x) ∧
      AlgebraicIndependent K (entries (arms (f.toRingHom ∘ x) Z)) := by
  let T := FrameField ι n L
  let B := AlgebraicClosure T
  let f := IsScalarTower.toAlgHom K L B
  let g := IsScalarTower.toAlgHom L T B
  let Z := (genericBases ι n L).map g.toRingHom
  have hz : AlgebraicIndependent L Z.entries :=
    (free_variables L (WIndex ι n)).map (f := g) g.injective.injOn
  have hx : AlgebraicIndependent K (f.toRingHom ∘ x) := hi.map (f := f) f.injective.injOn
  refine ⟨B,inferInstance,inferInstance,inferInstance,f,Z,hx,independent_of_frames ?_⟩
  exact hx.sumElim_of_tower (fun _ ⟨i,he⟩ => ⟨x i,he⟩) hz

theorem common_frame (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
      (F : ↥(solutions (geometricCell K ι n) a m) →
           ↥(solutions (geometricCell K ι n) a m) → ChainPair (heights s) k L),
      (∀ P Q, code (F P Q) = expandMarks s (profile P Q)) ∧
      (∀ P Q, AlgebraicIndependent K (entries (F P Q).ar)) ∧
      (∀ P Q U V, (F P Q).ar = (F U V).ar) ∧
      (∀ P Q V v, (F P Q).leftAt v = (F P V).leftAt v) := by
  obtain ⟨x,hi,hg,_⟩ := generic_entries K ι n
  obtain ⟨L,_,_,_,f,Z,hx,ha⟩ := extend_frames hi
  let y := f.toRingHom ∘ x
  let g := cellFrame (cellOver L y)
  have he (i j r) : g i j r = f (geometricCell K ι n i j r) := by
    rw [hg]
    exact cell_image f.toRingHom x i j r
  let w : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions g a m) :=
    fun P => ⟨_,solution_fieldImage f he P.property⟩
  choose F har hh _ hc using fun P Q => make_pair s hx Z (w P) (w Q)
  refine ⟨L,inferInstance,inferInstance,F,?_,?_,?_,?_⟩
  · intro P Q
    exact (hc P Q).trans (congrArg (expandMarks s) (ordinary_image f he a m P.val Q.val))
  · intro P Q
    rw [har]
    exact ha
  · intro P Q U V
    rw [har,har]
  intro P Q V v
  rcases v with _ | ⟨i,t⟩
  · exact (hh P Q).trans (hh P V).symm
  obtain ⟨p,hp,cp⟩ := plane_at_flags (K := K) s (w P)
  have ex := independent_exact s hx p cp
  rw [hp] at ex
  have good : Good k (w P).val := by rw [← hh P Q]; exact (F P Q).goodH
  have hs : Subsingleton (Chain (heights s i) (arms y Z i) (w P).val) :=
    arms_unique (w := AlgHom.id K L) s ex Z rfl good (extend_id _ ) i
  have eq (z : ChainPair (heights s) k L) (e : z.ar = arms y Z) (d : z.H = (w P).val) :
      ∃ c : Chain (heights s i) (arms y Z i) (w P).val, c.W t = z.leftAt (some (i,t)) := by
    rcases z with ⟨ar,H,D,hH,hD,l,r⟩
    dsimp only at e d
    subst ar H
    exact ⟨l i,rfl⟩
  obtain ⟨c,ec⟩ := eq _ (har P Q) (hh P Q)
  obtain ⟨c',ec'⟩ := eq _ (har P V) (hh P V)
  exact ec.symm.trans ((congrArg (fun l => l.W t) (hs.elim c c')).trans ec')

end Generic

end ThreePlane.Profile
