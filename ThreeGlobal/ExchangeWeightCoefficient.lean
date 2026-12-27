module

public import ThreeGlobal.ExchangeWeightLine

/-!
# Constant coefficients on the space of extensions

A nonzero coefficient stays nonzero on any tested line when all the
coefficient minors vanish. Over a closed field it is constant on that
line. Constant-field directions suffice by polynomial density.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Matrix ThreePlane.Pair ThreePlane.Profile Block CutField MvPolynomial

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ}
    {e : J ≃ Block.Index d ⊕ T} {p : MvPolynomial J K}
    {M W : Family d L} {U : VertexMaps d d L}

private theorem projection_eval {m l : ℕ} {S : Type}
    (A : Matrix (Fin m) (Fin l) L) (B : Matrix (Fin m) (Fin m) L)
    (D : Matrix (Fin l) (Fin l) L) (z : Fin m → Fin l → S) (u : S → L) :
    (A.map (C : L →+* MvPolynomial S L) +
      B.map (C : L →+* MvPolynomial S L) * Matrix.of (fun i j => X (R := L) (z i j)) *
        (1 - D.map (C : L →+* MvPolynomial S L))).map (eval u) =
    A + B * Matrix.of (fun i j => u (z i j)) * (1 - D) := by
  have cs {s t : ℕ} (N : Matrix (Fin s) (Fin t) L) :
      (N.map C).map (eval u) = N := Matrix.ext fun i j => eval_C _
  have vs : (Matrix.of (fun i j => X (R := L) (z i j))).map (eval u) =
      Matrix.of (fun i j => u (z i j)) := Matrix.ext fun i j => eval_X _
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul,Matrix.map_mul,
    Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),cs,cs,cs,vs]

private theorem project_polynomial (q : MvPolynomial (Block.Index d) K)
    (M : Family d L) (U : VertexMaps d d L) :
    ∃ f : MvPolynomial (Block.Index d) L, ∀ Y : Family d L,
      eval (values Y) f = aeval (values (M + Projection.first U Y)) q := by
  induction q using MvPolynomial.induction_on with
  | C k => exact ⟨C (algebraMap K L k),fun Y => by rw [eval_C,aeval_C]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun Y => by rw [map_add,map_add,hf,hg]⟩
  | mul_X p t hp =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨b,i,j⟩ := t
    let c : L →+* MvPolynomial (Block.Index d) L := C
    let Z : Matrix (Fin (d (armTarget b))) (Fin (d (armSource b))) (MvPolynomial (Block.Index d) L) :=
      Matrix.of fun i j => X ⟨b,i,j⟩
    let A := (M b).map c + (U (armTarget b)).map c * Z * (1 - (U (armSource b)).map c)
    refine ⟨f * A i j,fun Y => ?_⟩
    rw [map_mul,map_mul,hf,aeval_X]
    exact congrArg ((aeval (values (M + Projection.first U Y)) p) * ·)
      (congrArg (fun B => B i j)
        (projection_eval (M b) (U (armTarget b)) (U (armSource b))
          (fun i j => ⟨b,i,j⟩) (values Y)))

theorem project_constant [Infinite K] (q : MvPolynomial (Block.Index d) K)
    (h : ∀ Y : Family d L, (∀ i, values Y i ∈ Set.range (algebraMap K L)) →
      aeval (values (M + Projection.first U Y)) q = aeval (values M) q) (Y : Family d L) :
    aeval (values (M + Projection.first U Y)) q = aeval (values M) q := by
  obtain ⟨f,hf⟩ := project_polynomial q M U
  have id : f - C (aeval (values M) q) = 0 := by
    by_contra bad
    obtain ⟨y,hy⟩ := nonvanishing_constants K bad
    let Z : Family d L := fun b => Matrix.of fun i j => algebraMap K L (y ⟨b,i,j⟩)
    apply hy
    change eval (values Z) _ = 0
    rw [map_sub,eval_C,hf,h Z (fun i => ⟨y i,rfl⟩),sub_self]
  rw [← hf,sub_eq_zero.mp id,eval_C]

private theorem coefficient_at (i : T →₀ ℕ) (F : Family d L) :
    (plug K e (values F) p).coeff i =
      aeval (values F) ((separate e X p).coeff i) := by
  rw [← separate_val e X p (a := values F) (funext (aeval_X _)),coeff_map,coeff_map,chart_val]

private theorem line_value [IsAlgClosed L] (q : MvPolynomial (Block.Index d) K)
    (nz : ∀ c : L, aeval (values (M+c • W)) q ≠ 0) :
    aeval (values (M+W)) q = aeval (values M) q := by
  obtain ⟨f,hf⟩ := Realize.polynomial_line (MvPolynomial.map (algebraMap K L) q)
    (values M) (values W)
  have ev (c : L) : f.eval c = aeval (values (M+c • W)) q := by
    rw [hf,eval_map]
    rfl
  have deg : f.degree = 0 := by
    by_contra h
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_root f h
    exact nz c ((ev c).symm.trans hc)
  have m : f.natDegree = 0 := by rw [Polynomial.natDegree,deg]; rfl
  have eq : f.eval 1 = f.eval 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero m,Polynomial.eval_C,Polynomial.eval_C]
  rwa [ev,ev,one_smul,zero_smul,add_zero] at eq

variable [Fintype ι] [CharZero K] [IsAlgClosed L] {I : Subspaces d L}

theorem coefficient_extension (hp : Prime p) (mix : ∃ j, e.symm (.inr j) ∈ p.vars)
    (hi : AlgebraicIndependent K (values M)) (proj : Projection ⊥ I U)
    (free : ∀ V : Family d L, keeps V I →
        ∃ D : Derivation K L L, (∀ b, (M b).map D = V b) ∧ ∀ v, (U v).map D = 0)
    (agree : ∀ W, Window I I W → ∀ i j,
      (plug K e (values M) p).coeff i * (plug K e (values (M+W)) p).coeff j =
      (plug K e (values (M+W)) p).coeff i * (plug K e (values M) p).coeff j)
    {i : T →₀ ℕ} (nz : (plug K e (values M) p).coeff i ≠ 0) (Y : Family d L) :
    (plug K e (values (M + Projection.first U Y)) p).coeff i =
      (plug K e (values M) p).coeff i := by
  rw [coefficient_at,coefficient_at]
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply project_constant (K := K)
  intro Z hZ
  apply line_value
  intro c
  rw [← coefficient_at]
  intro zero
  have w := (proj.first_window (keeps_bot Z)).along c
  apply plug_ne_zero_extension hp mix hi proj free hZ c
  ext1 j
  have eq := agree _ w i j
  rw [zero,zero_mul,mul_eq_zero] at eq
  exact eq.resolve_left nz

end ThreePlane.Exchange.Obstruction
