module

public import ThreeGlobal.RankObstructionVelocity

/-!
# Schur families of Euler square zero

For the orbit of a family whose differential has codimension at most
one we specialize the arrows to constants, carrying witnesses for
the differential rank. Independent bases stay fixed. If the general
orbit point is dependent, the codimension-one test shows that the
two points are conjugate over the constants.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Set Cardinal

variable {K : Type} [Field K] [Algebra K L]

private theorem rebase_lift {R : Subalgebra K L} (f : R →ₐ[K] L) (g : Frames a L)
    (inc : Independent.closure K (frameValues g) ≤ R)
    (fixed : ∀ x : R, x.val ∈ Independent.closure K (frameValues g) → f x = x.val)
    (P : Family a R) :
    ∃ y : Index a → R, R.val ∘ y = values (rebase g (fun e => (P e).map R.val)) ∧
      f ∘ y = values (rebase g (fun e => (P e).map f)) := by
  let A : VertexMaps a a R := fun v => Matrix.of fun i j =>
    ⟨(g v).val i j,inc (Independent.coord K (frameValues g) ⟨v,i,j⟩).prop⟩
  let B : VertexMaps a a R := fun v => Matrix.of fun i j =>
    ⟨((g v)⁻¹).val i j,inc (inv_mem K g v i j)⟩
  have ha (v) : (A v).map f = (g v).val := by
    ext i j
    exact fixed _ (Independent.coord K (frameValues g) ⟨v,i,j⟩).prop
  have hb (v) : (B v).map f = ((g v)⁻¹).val := by
    ext i j
    exact fixed _ (inv_mem K g v i j)
  let U : Family a R := fun e => A (armTarget e) * P e * B (armSource e)
  have he (φ : R →ₐ[K] L) (x : ∀ v, (A v).map φ = (g v).val)
      (z : ∀ v, (B v).map φ = ((g v)⁻¹).val) :
      φ ∘ values U = values (rebase g (fun e => (P e).map φ)) := by
    funext i
    have eq : (U i.1).map φ = rebase g (fun e => (P e).map φ) i.1 := by
      rw [show U i.1 = _ from rfl,Matrix.map_mul, Matrix.map_mul,x,z]
      rfl
    exact congrArg (fun C => C i.2.1 i.2.2) eq
  exact ⟨values U,he R.val (fun _ => rfl) (fun _ => rfl),he f ha hb⟩

variable [Fintype ι] [IsAlgClosed K]

private theorem specialized_orbit (big : ℵ₀ ≤ Algebra.trdeg K L)
    {M W : Family a L} (h : Supplements M W) :
    ∃ (R : Subalgebra K L) (f : R →ₐ[K] L) (y : Index a → R)
      (P Q : Family a L) (g : Frames a L),
      AlgebraicIndependent K (frameValues g) ∧
      Supplements P Q ∧ (W = 0 → Q = 0) ∧
      (∀ i, values P i ∈ range (algebraMap K L)) ∧
      R.val ∘ y = values (rebase g M) ∧ f ∘ y = values (rebase g P) := by
  classical
  obtain ⟨S,hs,hm,hw,he⟩ := h.witnesses K
  let x : S → L := Subtype.val
  have hx : range x = S := Subtype.range_val
  have : Finite S := hs
  obtain ⟨z,hz⟩ := fresh_over (FrameIndex a) big x
  obtain ⟨g,rfl⟩ := realize_frames hz
  have hi : AlgebraicIndependent K (frameValues g) :=
    hz.restrictScalars (algebraMap K _).injective
  obtain ⟨R,f,le,hk,inc,fixed⟩ := specialize x hz
  rw [hx] at le hk
  let P : Family a R := fun e => Matrix.of fun i j => ⟨M e i j,le (hm ⟨⟨e,i,j⟩,rfl⟩)⟩
  let Q : Family a R := fun e => Matrix.of fun i j => ⟨W e i j,le (hw ⟨⟨e,i,j⟩,rfl⟩)⟩
  obtain ⟨y,hj,hf⟩ := rebase_lift f g inc fixed P
  refine ⟨R,f,y,_,_,g,hi,he R le f P Q (fun _ => rfl) (fun _ => rfl),?_,?_,hj,hf⟩
  · intro ew
    funext e
    ext i j
    have eq : Q e i j = 0 := Subtype.ext (congrArg (fun A => A e i j) ew)
    rw [Matrix.map_apply,eq,map_zero]
    rfl
  intro i
  exact hk (values P i) (hm ⟨i,rfl⟩)

variable [CharZero K] [IsAlgClosed L] {M W : Family a L}

theorem Supplements.dichotomy (big : ℵ₀ ≤ Algebra.trdeg K L) (h : Supplements M W) :
    Defined K M ∨ (General K M ∧ W ≠ 0) := by
  classical
  obtain ⟨R,f,y,P,Q,g,hi,hpq,hzero,hk,hj,hf⟩ := specialized_orbit big h
  have hd := supplements_derivative hpq hk hi
  have key (σ : L ≃ₐ[K] L) (e : ∀ i, σ (R.val (y i)) = f (y i)) : Defined K M := by
    apply defined_of_specialization (M := M) (g := g) (σ := σ) hk
    funext t
    ext i j
    let k : Index a := ⟨t,i,j⟩
    exact (congrArg σ (congrFun hj k).symm).trans ((e k).trans (congrFun hf k))
  by_cases hj' : AlgebraicIndependent K (R.val ∘ y)
  · by_cases hw : W = 0
    · rw [hzero hw] at hd
      have : CharZero L := Algebra.charZero_of_charZero K L
      have hf' : AlgebraicIndependent K (f ∘ y) := by
        rw [hf,algebraicIndependent_iff_separating_derivations]
        intro i
        obtain ⟨D,t,e⟩ := hd (fun j => if j = i then 1 else 0)
        have z (j) : values (rebase g (0 : Family a L)) j = 0 := by simp [values,rebase]
        simp only [z,mul_zero,add_zero] at e
        exact ⟨D,by simp [e],fun j hj => by simp [e,hj]⟩
      obtain ⟨σ,e⟩ := match_parameters hj' hf'
      exact .inl (key σ e)
    rw [hj] at hj'
    exact .inr ⟨⟨g,hj'⟩,hw⟩
  rw [← hf] at hd
  obtain ⟨σ,e⟩ := codim_one_specialization f R.val Subtype.val_injective y hj'
    (values (rebase g Q)) hd
  exact .inl (key σ e)

theorem defined_of_rigid (big : ℵ₀ ≤ Algebra.trdeg K L) (h : Rigid M) : Defined K M :=
  ((supplements_zero.mpr h).dichotomy big).resolve_right (fun e => e.2 rfl)

theorem Schur.general (big : ℵ₀ ≤ Algebra.trdeg K L) (s : Schur M) (ha : Live a)
    (hq : euler (asInt a) (asInt a) = 0) (hn : ¬Defined K M) : General K M := by
  obtain ⟨W,h⟩ := s.supplement ha hq.ge
  exact ((h.dichotomy big).resolve_left hn).1

end ThreePlane.Exchange.Obstruction
