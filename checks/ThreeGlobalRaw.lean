import ThreeGlobal
import Lean.Util.FoldConsts

/- Independent consumer for the geometric assertions of ThreeGlobal.
The parameter index set is unfolded by the first theorem below. -/
noncomputable section
namespace ExplicitFlagAudit

open Module AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Schubert.Atlas
open ThreePlane ThreePlane.Frame ThreePlane.Bridge

theorem indices (ι : Type) (n : ℕ) :
    strictIndices ι n = {t : ι × Fin n × Fin n | t.2.1 < t.2.2} := rfl

variable {K ι : Type} [Field K] {k n m : ℕ}

abbrev R (K ι : Type) [Field K] (n : ℕ) :=
  MvPolynomial ↥(strictIndices ι n) K
abbrev F (K ι : Type) [Field K] (n : ℕ) := FractionRing (R K ι n)
abbrev E (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (F K ι n)
abbrev Gal (K ι : Type) [Field K] (n : ℕ) := E K ι n ≃ₐ[F K ι n] E K ι n

/-- In column j and row r the free parameters have j < r. -/
def mat {A : Type} [CommRing A] (φ : R K ι n →+* A) (i : ι) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r j => if h : j < r then φ (MvPolynomial.X ⟨(i,j,r),h⟩)
                      else if j = r then 1 else 0

theorem mat_eq {A : Type} [CommRing A] (φ : R K ι n →+* A) (i : ι) :
    mat φ i = cellMatrix (φ ∘ cellParameters K ι n) i := by
  ext r j
  by_cases h : j < r <;> simp [mat, cellMatrix, h]
  exact (congrArg φ (cellParameters_strict K ⟨(i,j,r),h⟩)).symm

theorem unit_det {A : Type} [CommRing A] (φ : R K ι n →+* A) (i : ι) :
    (mat φ i).det = 1 := by
  rw [mat_eq, cellMatrix_det]

def columns (K ι : Type) [Field K] (n : ℕ) (i : ι) :=
  (mat (algebraMap (R K ι n) (E K ι n)) i).col

theorem columns_eq (K ι : Type) [Field K] (n : ℕ) :
    columns K ι n = fun i => ⇑(geometricCell K ι n i) := by
  funext i j r
  rw [columns, mat_eq, cellMatrix_columns, geometricCell]
  apply congrFun (congrFun (congrArg DFunLike.coe
    (congrFun (cellFrame_congr (x := algebraMap (R K ι n) (E K ι n) ∘ cellParameters K ι n)
      (y := cellOver (E K ι n) (cellVariables K ι n)) ?_) i)) j) r
  intro t
  rw [Function.comp_apply, cellParameters_strict, cellOver_strict,
    IsScalarTower.algebraMap_apply (R K ι n) (F K ι n)]
  rfl

def minorTest {A : Type} [CommRing A] (φ : R K ι n →+* A) (a : ι → Fin k → ℕ)
    (m : ℕ) (W : Submodule A (Fin n → A)) : Prop :=
  ∀ i j, ∀ r : Fin (k - (j.val + 1) + 1) → Fin n,
    (∀ u, m + (j.val + 1) - a i j ≤ (r u).val) →
    ∀ x : Fin (k - (j.val + 1) + 1) → W,
      (Matrix.of fun u v => ∑ l, (mat φ i).adjugate (r u) l * (x v).val l).det = 0

theorem minors {A : Type} [CommRing A] (φ : R K ι n →+* A) (a : ι → Fin k → ℕ)
    (m : ℕ) (W : Submodule A (Fin n → A)) :
    rule (universalRows K n a m) A φ W = ⊥ ↔ minorTest φ a m W := by
  unfold rule
  rw [equations_bot]
  unfold baseRows universalRows
  rw [cellRows_map]
  have eqn (i : ι) (j : Fin k) (r : Fin n)
      (hr : m + (j.val + 1) - a i j ≤ r.val) (v : W) :
      rowRead (cellRows (φ ∘ cellParameters K ι n) a m (i,j) r) v.val =
        ∑ l, (mat φ i).adjugate r l * v.val l := by
    rw [mat_eq, rowRead_apply, cellRows, suffixRows, prescribedPivots, ite_eq_right (not_lt.mpr hr)]
    rfl
  constructor
  · intro h i j r hr x
    have d := h (i,j) r x
    have e := funext fun u => funext fun v => eqn i j (r u) (hr u) (x v)
    rw [← e]
    exact d
  · rintro h ⟨i,j⟩ r x
    by_cases hr : ∀ u, m + (j.val + 1) - a i j ≤ (r u).val
    · have e := funext fun u => funext fun v => eqn i j (r u) (hr u) (x v)
      rw [e]
      exact h i j r hr x
    · push Not at hr
      obtain ⟨u,hu⟩ := hr
      apply Matrix.det_eq_zero_of_row_eq_zero u
      intro v
      rw [Matrix.of_apply, rowRead_apply, cellRows, suffixRows, prescribedPivots, ite_eq_left hu]
      simp

abbrev BaseProduct (K ι : Type) [Field K] (n m : ℕ) : Scheme.{0} :=
  (Spec ↧(R K ι n)) ⨯ Grass (Fin n) (Fin 0) m

def planeOf {A : Type} [CommRing A] (x : Spec ↧A ⟶ BaseProduct K ι n m) :
    Submodule A (Fin n → A) :=
  (grassPoints (Fin n) (Fin 0) m ↧A (x ≫ prod.snd)).toSubmodule.map
    (LinearMap.fst A (Fin n → A) (Fin 0 → A))

def IsIncidence (a : ι → Fin k → ℕ) {Z : Scheme.{0}}
    (i : Z ⟶ BaseProduct K ι n m) : Prop :=
  IsClosedImmersion i ∧
    ∀ (A : Type) [CommRing A] (x : Spec ↧A ⟶ BaseProduct K ι n m),
      (∃ y, y ≫ i = x) ↔ minorTest (Spec.preimage (x ≫ prod.fst)).hom a m (planeOf x)

theorem unmarked (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    IsIncidence a (ThreePlane.Closed.inclusion (compatible (universalRows K n a m)) m) := by
  refine ⟨inferInstance, fun A _ x => ?_⟩
  exact (ThreePlane.Closed.lift_iff _ _ x).trans
    (minors (Spec.preimage (x ≫ prod.fst)).hom a m (planeOf x))

abbrev PL (m : ℕ) (a : ι → Fin k → ℕ) (c : ι → Fin n → Fin n → E K ι n) :=
  {P : Submodule (E K ι n) (Fin n → E K ι n) //
    finrank (E K ι n) P = k ∧ ∀ (i : ι) (j : Fin k), j.val + 1 ≤
      finrank (E K ι n) ↥(P ⊓ Submodule.span (E K ι n)
        (c i '' {l : Fin n | l.val < m + (j.val + 1) - a i j}))}

abbrev Lift {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K ι n m) :=
  {y : Spec ↧(E K ι n) ⟶ Z // y ≫ i ≫ prod.fst =
    Spec.map (CommRingCat.ofHom (algebraMap (R K ι n) (E K ι n)))}

def actsP {a : ι → Fin k → ℕ} {c : ι → Fin n → Fin n → E K ι n}
    (σ : Gal K ι n) (P Q : PL m a c) : Prop :=
  ∀ v, v ∈ P.val ↔ (fun j => σ (v j)) ∈ Q.val

def actsL {Z : Scheme.{0}} {i : Z ⟶ BaseProduct K ι n m}
    (σ : Gal K ι n) (x y : Lift i) : Prop :=
  Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val = y.val

def AllPerms {G X : Type*} (r : G → X → X → Prop) : Prop :=
  ∀ p : X ≃ X, ∃ σ : G, ∀ x, r σ x (p x)

def AllPairs {G X : Type*} (r : G → X → X → Prop) : Prop :=
  ∀ x y z t : X, x ≠ y → z ≠ t → ∃ σ : G, r σ x z ∧ r σ y t

theorem relation {G X : Type*} [Group G] (ρ : G →* Equiv.Perm X)
    (r : G → X → X → Prop) (h : ∀ σ x y, r σ x y ↔ ρ σ x = y) :
    (AllPerms r ↔ Function.Surjective ρ) ∧ (AllPairs r ↔ ThreePlane.Cover.Twice ρ) := by
  constructor
  · constructor
    · intro H p
      obtain ⟨σ,hσ⟩ := H p
      exact ⟨σ, Equiv.Perm.ext fun x => (h _ _ _).mp (hσ x)⟩
    · intro H p
      obtain ⟨σ,hσ⟩ := H p
      exact ⟨σ, fun x => (h _ _ _).mpr (DFunLike.congr_fun hσ x)⟩
  · simp only [AllPairs, ThreePlane.Cover.Twice, h]

theorem vector_move (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ)
    (σ : Gal K ι n) (P Q : PL m a (fun i => ⇑(geometricCell K ι n i))) :
    actsP σ P Q ↔ geometricAction K n m a σ P = Q := by
  constructor
  · intro h
    apply Subtype.ext
    change conjugatePlane σ P.val = Q.val
    ext x
    rw [mem_conjugatePlane, h]
    simp
  · rintro rfl v
    change v ∈ P.val ↔ (fun j => σ (v j)) ∈ conjugatePlane σ P.val
    rw [mem_conjugatePlane]
    simp

theorem scheme_move (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ)
    (σ : Gal K ι n)
    (x y : Lift (ThreePlane.Closed.inclusion (compatible (universalRows K n a m)) m)) :
    actsL σ x y ↔ incidenceAction K n m a σ x = y :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

open ThreePlane.Trait

/-- For any proper determinantal incidence with finite geometric fiber and
no tangent directions, identify that fiber over the specified field. -/
theorem splitFiber {A L : Type} [CommRing A] [Field L] [IsAlgClosed L]
    (φ : A →+* L) {M : ArrayRows ι k n A} {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)}
    (hy : AtFlags M (Spec.map (CommRingCat.ofHom φ)) g a m)
    (hn : n = k + m) (hf : Finite ↥(solutions g a m))
    (hb : ¬ Branch (projection M m) (Spec.map (CommRingCat.ofHom φ))) :
    let f := projection M m
    let y := Spec.map (CommRingCat.ofHom φ)
    let B := ↥(solutions g a m) → L
    ∃ j : pullback f y ≅ Spec ↧B,
      j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L B)) = pullback.snd f y := by
  obtain ⟨_, _, he⟩ := affine_special φ
  rw [← he] at hy hb
  have := isFinite_stalk_of_finite_lifts (projection M m) (affine_prime φ) (L := L)
    ((fieldLifts hy hn).finite_iff.mpr hf)
  obtain ⟨S,_,_,_,⟨C⟩⟩ := Trait.affine (projection M m) (affine_prime φ)
  let T := specialAlgebra C L
  let e := (Cover.ordinaryEquiv (T.no_first hb)).trans
    (AlgEquiv.piCongrLeft' L (fun _ => L) (T.planes hy hn))
  obtain ⟨j,hj⟩ := Duality.chart_fiber_iso C he
  exact Duality.change_algebra j hj e

theorem read_lift {L : Type} [Field L] [IsAlgClosed L]
    (M : ArrayRows ι k n (R K ι n)) {a : ι → Fin k → ℕ}
    {g : ι → Frame L (Fin n)} {y : Spec ↧L ⟶ Spec ↧(R K ι n)}
    (hy : AtFlags M y g a m) (hn : n = k + m) (x : Above (projection M m) y) :
    (fieldLifts hy hn x).val =
      planeOf (x.val ≫ ThreePlane.Closed.inclusion (compatible M) m) := by
  let i := ThreePlane.Closed.inclusion (compatible M) m
  let read := fun z : Spec ↧L ⟶ Grass (Fin n) (Fin 0) m =>
    ThreePlane.Closed.rawPlane (grassPoints (Fin n) (Fin 0) m ↧L z)
  exact (fieldLifts_apply hy hn x).trans
    (congrArg read (Category.assoc x.val i prod.snd).symm)

/-- This statement uses explicit matrix columns, actual geometric points, and the
rank test on *all* coefficient rings in IsIncidence. The splitting is over E.
Neither normality nor a separate transposition hypothesis is an input. -/
theorem audit (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    let P := PL m a (columns K ι n)
    let y := Spec.map (CommRingCat.ofHom (algebraMap (R K ι n) (E K ι n)))
    let B := P → E K ι n
    let rp : Gal K ι n → P → P → Prop := actsP
    Finite P ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K ι n m),
      let f := i ≫ prod.fst
      let rl : Gal K ι n → Lift i → Lift i → Prop := actsL
      IsIncidence a i ∧
      (∃ j : pullback f y ≅ Spec ↧B,
        j.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (E K ι n) B)) = pullback.snd f y) ∧
      Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card P ∧
      (∃ e : Lift i ≃ P, (∀ x, (e x).val = planeOf (x.val ≫ i)) ∧
        ∀ σ x z, rl σ x z ↔ rp σ (e x) (e z)) ∧
      (0 < Nat.card P →
        (min k (n - k) ≤ 3 → AllPerms rp ∧ AllPerms rl) ∧
        (AllPerms rp ↔ AllPairs rp) ∧ (AllPerms rl ↔ AllPairs rl)) := by
  rw [columns_eq]
  have s : Shape a n m := ⟨hn, rows, bound, area⟩
  obtain ⟨hf,hb⟩ := geometric_cell_finite K s
  let e := fieldLifts (generic_rows K n m a) hn
  have hp := relation (geometricAction K n m a) _ (vector_move K n m a)
  have hl := relation (incidenceAction K n m a) _ (scheme_move K n m a)
  have hs := splitFiber (algebraMap (R K ι n) (E K ι n)) (generic_rows K n m a) hn hf hb
  dsimp only
  refine ⟨hf, SchubertIncidence K n m a,
    ThreePlane.Closed.inclusion (compatible (universalRows K n a m)) m,
    unmarked K n m a, hs,
    e.finite_iff.mpr hf, Nat.card_congr e, ⟨e, ?_, ?_⟩, ?_⟩
  · exact read_lift _ (generic_rows K n m a) hn
  · intro σ x z
    exact (scheme_move K n m a σ x z).trans
      (e.injective.eq_iff.symm.trans ((iff_of_eq (congrArg (fun w => w = e z)
        (incidence_equivariant K a hn σ x))).trans
          (vector_move K n m a σ (e x) (e z)).symm))
  · intro hd
    obtain ⟨⟨P⟩,_⟩ := Nat.card_pos_iff.mp hd
    have pos : ∃ H, Solution (geometricCell K ι n) a m H := ⟨P.val,P.property⟩
    refine ⟨fun small => ?_,
      hp.1.trans ((Place.symmetric_iff_twice s pos).trans hp.2.symm),
      hl.1.trans ((Place.incidence_symmetric_iff_twice s pos).trans hl.2.symm)⟩
    have both := Place.schubert_symmetric_min s small pos
    exact ⟨hp.1.mpr both.1, hl.1.mpr both.2⟩

/-- An entirely raw statement for planes, including the parameter index,
rational function field, lower triangular flags, and coordinate action. -/
theorem raw (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    let D := {t : ι × Fin n × Fin n // t.2.1 < t.2.2}
    let A := MvPolynomial D K
    let L := FractionRing A
    let Ω := AlgebraicClosure L
    let u : D → Ω := fun t => algebraMap A Ω (MvPolynomial.X t)
    let c : ι → Fin n → Fin n → Ω := fun i j r =>
      if h : j < r then u ⟨(i,j,r),h⟩ else if j = r then 1 else 0
    let X := {H : Submodule Ω (Fin n → Ω) //
      finrank Ω H = k ∧ ∀ (i : ι) (j : Fin k), j.val + 1 ≤
        finrank Ω ↥(H ⊓ Submodule.span Ω
          (c i '' {l : Fin n | l.val < m + (j.val + 1) - a i j}))}
    let moves := fun (σ : Ω ≃ₐ[L] Ω) (P Q : X) =>
      ∀ v, v ∈ P.val ↔ (fun j => σ (v j)) ∈ Q.val
    let full := ∀ p : X ≃ X, ∃ σ : Ω ≃ₐ[L] Ω, ∀ x, moves σ x (p x)
    AlgebraicIndependent K u ∧ Finite X ∧
      (0 < Nat.card X →
        (min k (n - k) ≤ 3 → full) ∧
        (full ↔ ∀ x y z t : X, x ≠ y → z ≠ t →
          ∃ σ : Ω ≃ₐ[L] Ω, moves σ x z ∧ moves σ y t)) := by
  have indep : AlgebraicIndependent K (fun t : ↥(strictIndices ι n) =>
      algebraMap (R K ι n) (E K ι n) (MvPolynomial.X t)) := by
    let f := IsScalarTower.toAlgHom K (R K ι n) (E K ι n)
    have inj : Function.Injective f :=
      (algebraMap (F K ι n) (E K ι n)).injective.comp (IsFractionRing.injective _ _)
    exact (MvPolynomial.algebraicIndependent_X _ K).map (f := f) inj.injOn
  obtain ⟨hf, _, _, _, _, _, _, _, h⟩ := audit K a hn rows bound area
  exact ⟨indep, hf, fun hd => ⟨fun small => ((h hd).1 small).1, (h hd).2.1⟩⟩

/-- The point and action results hold for every presentation of this closed
incidence. No choice of a representing scheme can change the action. -/
theorem exchange {Z T : Scheme.{0}} {i : Z ⟶ BaseProduct K ι n m}
    {j : T ⟶ BaseProduct K ι n m} {a : ι → Fin k → ℕ}
    (hi : IsIncidence a i) (hj : IsIncidence a j) :
    ∃ e : Lift i ≃ Lift j,
      (∀ x, (e x).val ≫ j = x.val ≫ i) ∧
      ∀ σ x y, actsL σ x y ↔ actsL σ (e x) (e y) := by
  have : IsClosedImmersion i := hi.1
  have : IsClosedImmersion j := hj.1
  have ex (x : Lift i) : ∃ z : Lift j, z.val ≫ j = x.val ≫ i := by
    obtain ⟨t,ht⟩ := (hj.2 _ (x.val ≫ i)).mpr
      ((hi.2 _ (x.val ≫ i)).mp ⟨x.val,rfl⟩)
    exact ⟨⟨t, by rw [← Category.assoc, ht, Category.assoc, x.property]⟩, ht⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext ((cancel_mono i).mp (by rw [← hf x, ← hf y, eq]))
    · intro y
      obtain ⟨t,ht⟩ := (hi.2 _ (y.val ≫ j)).mpr
        ((hj.2 _ (y.val ≫ j)).mp ⟨y.val,rfl⟩)
      let x : Lift i := ⟨t, by rw [← Category.assoc, ht, Category.assoc, y.property]⟩
      exact ⟨x, Subtype.ext ((cancel_mono j).mp ((hf x).trans ht))⟩
  refine ⟨Equiv.ofBijective f bij, hf, ?_⟩
  intro σ x y
  change actsL σ x y ↔ actsL σ (f x) (f y)
  unfold actsL
  rw [← cancel_mono i, ← cancel_mono j, Category.assoc, Category.assoc, hf, hf]

theorem all_presentations (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m)
    {Z : Scheme.{0}} (i : Z ⟶ BaseProduct K ι n m) (hi : IsIncidence a i) :
    let P := PL m a (columns K ι n)
    let acts : Gal K ι n → Lift i → Lift i → Prop := actsL
    Finite (Lift i) ∧ Nat.card (Lift i) = Nat.card P ∧
    (∃ e : Lift i ≃ P, (∀ x, (e x).val = planeOf (x.val ≫ i)) ∧
      ∀ σ x z, acts σ x z ↔ actsP σ (e x) (e z)) ∧
    (0 < Nat.card (Lift i) →
      (min k (n - k) ≤ 3 → AllPerms acts) ∧ (AllPerms acts ↔ AllPairs acts)) := by
  obtain ⟨_, T, j, hj, _, hfin, hcard, ⟨b,hb,hr⟩, h⟩ := audit K a hn rows bound area
  obtain ⟨e,he,transport⟩ := exchange hi hj
  have card := (Nat.card_congr e).trans hcard
  refine ⟨e.finite_iff.mpr hfin, card, ⟨e.trans b, ?_, ?_⟩, ?_⟩
  · intro x
    exact (hb _).trans (congrArg planeOf (he x))
  · exact fun σ x z => (transport σ x z).trans (hr σ _ _)
  intro hd
  have h' := h (by rw [← card]; exact hd)
  have perms : AllPerms (actsL (i := i)) ↔ AllPerms (actsL (i := j)) := by
    constructor
    · intro A p
      obtain ⟨σ,hσ⟩ := A (e.trans (p.trans e.symm))
      refine ⟨σ,fun y => ?_⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
        (transport σ _ _).mp (hσ x)
    · intro A p
      obtain ⟨σ,hσ⟩ := A (e.symm.trans (p.trans e))
      refine ⟨σ,fun x => (transport σ _ _).mpr ?_⟩
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using hσ (e x)
  refine ⟨fun small => perms.mpr ((h'.1 small).2), perms.trans (h'.2.2.trans ?_)⟩
  constructor
  · intro A u v x y huv hxy
    obtain ⟨σ,h₁,h₂⟩ := A _ _ _ _ (e.injective.ne huv) (e.injective.ne hxy)
    exact ⟨σ,(transport σ _ _).mpr h₁,(transport σ _ _).mpr h₂⟩
  · intro A u v x y huv hxy
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨σ,h₁,h₂⟩ := A u v x y (fun q => huv (congrArg e q)) (fun q => hxy (congrArg e q))
    exact ⟨σ,(transport σ _ _).mp h₁,(transport σ _ _).mp h₂⟩


/-- Independent interface for the primitive theorem. The solutions are
given by rank conditions on columns of the universal flag matrices. On
the left all permutations come from field automorphisms, tested vector
by vector. On the right they permute a numbered set of letters. -/
theorem primitive (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    let P := PL m a (columns K ι n)
    1 < Nat.card P →
    (∀ B : Setoid P, (∀ (σ : Gal K ι n) (X Y U V : P),
      B.r X Y → actsP σ X U → actsP σ Y V → B.r U V) →
        (∀ X Y, B.r X Y → X = Y) ∨ (∀ X Y, B.r X Y)) →
    ∃ j N : ℕ, 1 ≤ j ∧ 2*j ≤ N ∧ (1 < j → 2*j < N) ∧ Nat.card P = N.choose j ∧
      ∃ e : P ≃ {s : Finset (Fin N) // s.card = j}, ∀ p : P ≃ P,
        (∃ σ : Gal K ι n, ∀ X, actsP σ X (p X)) ↔
        ∃ τ : Fin N ≃ Fin N, ∀ X i, i ∈ (e X).val ↔ τ i ∈ (e (p X)).val := by
  rw [columns_eq]
  intro P hd hp
  have s : Shape a n m := ⟨hn, rows, bound, area⟩
  have h : Blocks.Primitive K n m a := by
    intro B hB
    apply hp B
    intro σ X Y U V e x y
    rw [← (vector_move K n m a σ X U).mp x, ← (vector_move K n m a σ Y V).mp y]
    exact hB σ X Y e
  obtain ⟨j,N,lo,hi,strict,_,d,e,w⟩ :=
    (Place.schubert_primitive s hd h).1.standard s
  refine ⟨j,N,lo,hi,strict,d,e,fun p => ?_⟩
  constructor
  · rintro ⟨σ,t⟩
    obtain ⟨τ,y⟩ := w.forward σ
    refine ⟨τ,fun X i => ?_⟩
    rw [← (vector_move K n m a σ X (p X)).mp (t X)]
    erw [y X,
      Exchange.Letters.subsetAction_apply,Exchange.Letters.mem_subsetPerm,
      Equiv.symm_apply_apply]
    rfl
  · rintro ⟨τ,t⟩
    obtain ⟨σ,y⟩ := w.backward τ
    refine ⟨σ,fun X => (vector_move K n m a σ X (p X)).mpr (e.injective ?_)⟩
    erw [y X]
    apply Subtype.ext
    apply Finset.ext
    intro i
    erw [Exchange.Letters.subsetAction_apply,Exchange.Letters.mem_subsetPerm,t,
      Equiv.apply_symm_apply]
    rfl


/-- A model stated only in terms of permutations and finite sets. At a
layer, once a permutation of the base is chosen, use one arbitrary
letter permutation per equivalence class, at the source indices. -/
inductive Tower (allow : Bool) : {Ω : Type} → (Equiv.Perm Ω → Prop) → Prop
  | point {Ω : Type} {A : Equiv.Perm Ω → Prop} (one : ∃ x : Ω, ∀ y, y = x)
      (all : ∀ p, A p) : Tower allow A
  | step {Ω I Λ : Type} [Fintype I] [Fintype Λ] {j : ℕ}
      {A : Equiv.Perm Ω → Prop} {Q : Equiv.Perm I → Prop}
      (e : Ω ≃ I × {s : Finset Λ // s.card = j}) (B : Setoid I)
      (lo : 1 ≤ j) (hi : 2 * j ≤ Fintype.card Λ)
      (preserve : ∀ δ, Q δ → ∀ i k, B.r (δ i) (δ k) ↔ B.r i k)
      (single : allow = false → ∀ i k, B.r i k → i = k)
      (old : Tower allow Q)
      (image : ∀ p, A p ↔ ∃ δ, Q δ ∧ ∃ σ : I → Equiv.Perm Λ,
        (∀ i k, B.r i k → σ i = σ k) ∧ ∀ x,
          (e (p x)).1 = δ (e x).1 ∧
          ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val) : Tower allow A

open Exchange.Wreath Exchange.Letters

theorem unpack {G Ω : Type} [Group G] {π : G →* Equiv.Perm Ω} {allow : Bool}
    (p : Iterated allow π) : Tower allow (fun q => ∃ g, π g = q) := by
  induction p with
  | @point G Ω _ π one =>
    refine .point one (fun p => ⟨1,?_⟩)
    obtain ⟨x,hx⟩ := one
    exact Equiv.ext fun y => (hx _).trans (hx _).symm
  | @layer G Ω Q I Λ _ _ _ _ π q j B e old lo hi inv single stage ih =>
    refine .step e B lo hi ?_ ?_ ih ?_
    · rintro _ ⟨δ,rfl⟩
      exact inv δ
    · intro k
      rw [single k]
      exact fun _ _ a => a
    intro p
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨δ,σ,c,h⟩ := stage.forward g
      refine ⟨q δ,⟨δ,rfl⟩,σ,c,fun x => ?_⟩
      obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
      erw [e.apply_symm_apply,h i y]
      refine ⟨rfl,fun u => ?_⟩
      simp only [subsetAction_apply,mem_subsetPerm,Equiv.symm_apply_apply]
    · rintro ⟨_,⟨δ,rfl⟩,σ,c,h⟩
      obtain ⟨g,hg⟩ := stage.backward δ σ c
      refine ⟨g,Equiv.ext fun x => e.injective ?_⟩
      obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
      specialize h (e.symm (i,y))
      rw [e.apply_symm_apply] at h
      erw [hg i y]
      refine Prod.ext h.1.symm (Subtype.ext (Finset.ext fun u => ?_))
      have w := h.2 ((σ i).symm u)
      simp only [Equiv.apply_symm_apply] at w
      erw [subsetAction_apply,mem_subsetPerm]
      exact w

theorem classification (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    let P := PL m a (columns K ι n)
    0 < Nat.card P →
    let A := fun p : Equiv.Perm P => ∃ σ : Gal K ι n, ∀ X, actsP σ X (p X)
    Tower true A ∧
      ((min k m ≤ 5 ∨ Fintype.card ι ≤ 3 ∧ min k m ≤ 8) → Tower false A) := by
  rw [columns_eq]
  intro P hd A
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  have eq : A = (fun p => ∃ σ, geometricAction K n m a σ = p) := by
    ext p
    constructor
    · rintro ⟨σ,h⟩
      exact ⟨σ,Equiv.ext fun x => (vector_move K n m a σ x (p x)).mp (h x)⟩
    rintro ⟨σ,rfl⟩
    exact ⟨σ,fun x => (vector_move K n m a σ x _).mpr rfl⟩
  rw [eq]
  exact ⟨unpack (Place.schubert_recursive s hd).1,
    fun h => unpack (Place.schubert_full_small s hd (.inr h)).1⟩


open Exchange.Realize

/-- Reverse the independent predicate definition without assuming the
given predicate is closed under products or inverse. -/
theorem pack {Ω : Type} {A : Equiv.Perm Ω → Prop} (t : Tower false A) :
    ∃ P : Subgroup (Equiv.Perm Ω), Full P.subtype ∧ ∀ p, p ∈ P ↔ A p := by
  induction t with
  | point one all => exact ⟨⊤,.point one,fun p => iff_of_true (Subgroup.mem_top _) (all p)⟩
  | @step Ω I Λ _ _ j A Q e B lo hi _ single _ image ih =>
    obtain ⟨G,prev,old⟩ := ih
    let W := wreathGroup G.subtype (subsetAction Λ j)
    let P := W.comap e.permCongrHom.toMonoidHom
    have actual : Wrap P.subtype G.subtype (subsetAction Λ j) e := by
      refine ⟨fun g => g.property,?_⟩
      intro a σ
      obtain ⟨w,hw⟩ := (wreath_wrap G.subtype (subsetAction Λ j)).backward a σ
      have eq := e.permCongrHom.apply_symm_apply w.val
      have p : e.permCongrHom.symm w.val ∈ P := by
        change e.permCongrHom (e.permCongrHom.symm w.val) ∈ W
        rw [eq]; exact w.property
      refine ⟨⟨_,p⟩,fun i x => ?_⟩
      exact (Equiv.congr_fun eq (i,x)).trans (hw i x)
    refine ⟨P,prev.layer lo hi (wrap_iff.mp actual),fun p => ?_⟩
    rw [image]
    constructor
    · intro hp
      obtain ⟨δ,σ,h⟩ := actual.forward ⟨p,hp⟩
      refine ⟨δ.val,(old _).mp δ.property,σ,fun i k a => congrArg σ (single rfl i k a),?_⟩
      intro x
      obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
      have a : e (p (e.symm (i,y))) = (δ.val i,subsetAction Λ j (σ i) y) := h i y
      rw [a,e.apply_symm_apply]
      exact ⟨rfl,fun u => by simp only [subsetAction_apply,mem_subsetPerm,Equiv.symm_apply_apply]⟩
    rintro ⟨δ,hδ,σ,_,h⟩
    refine ⟨⟨δ,(old _).mpr hδ⟩,σ,fun i y => ?_⟩
    specialize h (e.symm (i,y))
    rw [e.apply_symm_apply] at h
    change e (p (e.symm (i,y))) = (δ i,subsetAction Λ j (σ i) y)
    refine Prod.ext h.1 (Subtype.ext (Finset.ext fun u => ?_))
    have w := h.2 ((σ i).symm u)
    simp only [Equiv.apply_symm_apply] at w
    erw [subsetAction_apply,mem_subsetPerm]
    exact w.symm

/-- Every independent tower occurs for the given predicate on its
original set, with the same partitions over every allowed field. -/
theorem realization {Ω : Type} {A : Equiv.Perm Ω → Prop} (t : Tower false A) :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j = k * m) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        ∃ e : PL m a (columns K ι n) ≃ Ω,
          ∀ p, A p ↔ ∃ σ : Gal K ι n, ∀ X, actsP σ X (e.symm (p (e X))) := by
  obtain ⟨G,full,eq⟩ := pack t
  obtain ⟨ι,fi,n,m,k,a,⟨size,rows,bound,area⟩,hk,hm,pos,all⟩ := realize_both full
  refine ⟨ι,fi,n,m,k,a,size,hk,hm,pos,rows,bound,area,fun K _ _ _ => ?_⟩
  rw [columns_eq]
  obtain ⟨e,h⟩ := (all K).1
  refine ⟨e,fun p => ?_⟩
  rw [← eq p]
  constructor
  · intro hp
    obtain ⟨σ,l⟩ := h.backward ⟨p,hp⟩
    exact ⟨σ,fun X => (vector_move K n m a σ X _).mpr (e.eq_symm_apply.mpr (l X))⟩
  rintro ⟨σ,hσ⟩
  obtain ⟨g,hg⟩ := h.forward σ
  have diff : p = g.val := by
    ext x
    obtain ⟨X,rfl⟩ := e.surjective x
    exact (e.eq_symm_apply.mp ((vector_move K n m a σ X _).mp (hσ X))).symm.trans (hg X)
  exact diff.symm ▸ g.property

theorem from_action {G Ω : Type} [Group G] (π : G →* Equiv.Perm Ω)
    (r : G → Ω → Ω → Prop) (hr : ∀ σ x y, r σ x y ↔ π σ x = y) (h : Full π) :
    Tower false (fun p : Equiv.Perm Ω => ∃ σ : G, ∀ x, r σ x (p x)) := by
  have eq : (fun p : Equiv.Perm Ω => ∃ σ : G, ∀ x, r σ x (p x)) = (fun p => ∃ σ, π σ = p) := by
    ext p
    simp only [hr,Equiv.ext_iff]
  rw [eq]
  exact unpack h

/-- Unrestricted forward theorem in coordinates, for lifts of the
closed determinantal incidence as well as planes. The equivalence uses
the same field automorphism on both sets. -/
theorem unrestricted (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k * m) :
    let P := PL m a (columns K ι n)
    0 < Nat.card P →
    Tower false (fun p : Equiv.Perm P => ∃ σ : Gal K ι n, ∀ X, actsP σ X (p X)) ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ BaseProduct K ι n m), IsIncidence a i ∧
      Tower false (fun p : Equiv.Perm (Lift i) => ∃ σ : Gal K ι n, ∀ X, actsL σ X (p X)) ∧
      ∃ e : Lift i ≃ P, (∀ x, (e x).val = planeOf (x.val ≫ i)) ∧
        ∀ (σ : Gal K ι n) x z, actsL σ x z ↔ actsP σ (e x) (e z) := by
  rw [columns_eq]
  intro P hd
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  obtain ⟨u,v⟩ := Place.schubert_full s hd
  let e := fieldLifts (generic_rows K n m a) hn
  refine ⟨?_,_,_,unmarked K n m a,?_,e,read_lift _ (generic_rows K n m a) hn,?_⟩
  · exact from_action _ _ (vector_move K n m a) u
  · exact from_action _ _ (scheme_move K n m a) v
  intro σ x z
  exact (scheme_move K n m a σ x z).trans
    (e.injective.eq_iff.symm.trans ((iff_of_eq (congrArg (fun w => w = e z)
      (incidence_equivariant K a hn σ x))).trans
        (vector_move K n m a σ (e x) (e z)).symm))

/-- Equality of permutation predicates on an arbitrary underlying type.
No group structure or closure is assumed of the input predicate. -/
theorem exact_list {Ω : Type} (A : Equiv.Perm Ω → Prop) :
    Tower false A ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j = k * m) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        0 < Nat.card (PL m a (columns K ι n)) ∧
        ∃ e : PL m a (columns K ι n) ≃ Ω,
          ∀ p, A p ↔ ∃ σ : Gal K ι n, ∀ X, actsP σ X (e.symm (p (e X))) := by
  constructor
  · intro t
    obtain ⟨_,h,_⟩ := pack t
    obtain ⟨ι,fi,n,m,k,a,size,hk,hm,pos,rows,bound,area,all⟩ := realization t
    refine ⟨ι,fi,n,m,k,a,size,hk,hm,pos,rows,bound,area,fun K _ _ _ => ?_⟩
    obtain ⟨e,hg⟩ := all K
    exact ⟨(Nat.card_congr e).symm ▸ Nat.card_pos_iff.mpr ⟨h.nonempty,h.finite⟩,e,hg⟩
  rintro ⟨ι,t,n,m,k,a,hn,_,_,_,rows,bound,area,all⟩
  let K := AlgebraicClosure ℚ
  have z := all K
  rw [columns_eq] at z
  obtain ⟨hd,e,occ⟩ := z
  let q := e.permCongrHom.toMonoidHom.comp (geometricAction K n m a)
  have same : Exchange.SameAction (geometricAction K n m a) q e :=
    Exchange.SameAction.of_equivariant (fun σ X =>
      congrArg (fun Y => e (geometricAction K n m a σ Y)) (e.symm_apply_apply X).symm)
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  have eq : A = (fun p => ∃ σ, q σ = p) := by
    ext p
    rw [occ]
    constructor
    · rintro ⟨σ,h⟩
      refine ⟨σ,Equiv.ext fun x => ?_⟩
      obtain ⟨X,rfl⟩ := e.surjective x
      change e (geometricAction K n m a σ (e.symm (e X))) = _
      rw [e.symm_apply_apply]
      exact e.eq_symm_apply.mp ((vector_move K n m a σ X _).mp (h X))
    rintro ⟨σ,rfl⟩
    refine ⟨σ,fun X => (vector_move K n m a σ X _).mpr ?_⟩
    change _ = e.symm (e (geometricAction K n m a σ (e.symm (e X))))
    rw [e.symm_apply_apply]
    exact (e.symm_apply_apply _).symm
  rw [eq]
  exact unpack ((Place.schubert_full s hd).1.transfer same)

#check unrestricted
#print axioms unrestricted
#check exact_list
#print axioms exact_list

#check realization
#print axioms realization

#check classification
#print axioms classification

#check primitive
#print axioms primitive

#check raw
#check audit
#print axioms raw
#print axioms audit
#print axioms all_presentations
#print axioms ThreePlane.Place.schubert_symmetric_min
#print axioms ThreePlane.Place.symmetric_iff_twice
#print axioms ThreePlane.Place.incidence_symmetric_iff_twice

end ExplicitFlagAudit

/- Independent geometric consumer for the ordered distance data.
   The only field parameters are the strict lower matrix entries.
   Counts at the chosen raw plane include each distinct solution
   exactly once. Zero bins are discarded only after taking cardinalities. -/
namespace ExplicitDistanceAudit

open Module ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange

variable {K ι : Type} [Field K] {k n m : ℕ} {a : ι → Fin k → ℕ}


abbrev Slot (ι : Type) (n : ℕ) :=
  {t : ι × Fin n × Fin n // t.2.1 < t.2.2}
abbrev R (K ι : Type) [Field K] (n : ℕ) := MvPolynomial (Slot ι n) K
abbrev F (K ι : Type) [Field K] (n : ℕ) := FractionRing (R K ι n)
abbrev E (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (F K ι n)
abbrev Gal (K ι : Type) [Field K] (n : ℕ) := E K ι n ≃ₐ[F K ι n] E K ι n

def col (K ι : Type) [Field K] (n : ℕ) (i : ι) (j r : Fin n) : E K ι n :=
  if h : j < r then
    algebraMap (R K ι n) (E K ι n) (MvPolynomial.X ⟨(i,j,r),h⟩)
  else if j = r then 1 else 0

theorem col_eq (K ι : Type) [Field K] (n : ℕ) :
    col K ι n = fun i => ⇑(geometricCell K ι n i) := by
  funext i j r
  rw [geometricCell,cellFrame,basisOfColumns_coe,lower,col]
  by_cases h : j < r
  · rw [dite_eq_left h,ite_eq_left h,cellOver_strict _ _ ⟨(i,j,r),h⟩,
      IsScalarTower.algebraMap_apply (R K ι n) (F K ι n)]
    rfl
  rw [dite_eq_right h,ite_eq_right h]
  rfl

abbrev Raw (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {P : Submodule (E K ι n) (Fin n → E K ι n) //
      finrank (E K ι n) P = k ∧ ∀ i j, j.val + 1 ≤
        finrank (E K ι n) ↥(P ⊓ Submodule.span (E K ι n)
          (col K ι n i '' {l : Fin n | l.val < m + (j.val + 1) - a i j}))}

def read (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    Raw K n m a ≃ ↥(solutions (geometricCell K ι n) a m) :=
  Equiv.subtypeEquivRight fun P => by rw [col_eq]; rfl

theorem read_val (P : Raw K n m a) : (read K n m a P).val = P.val := rfl

def act (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    Gal K ι n →* Equiv.Perm (Raw K n m a) :=
  (read K n m a).symm.permCongrHom.toMonoidHom.comp (geometricAction K n m a)

theorem act_read (σ : Gal K ι n) (P : Raw K n m a) :
    read K n m a (act K n m a σ P) = geometricAction K n m a σ (read K n m a P) :=
  (read K n m a).apply_symm_apply _

theorem act_iff (σ : Gal K ι n) (P Q : Raw K n m a) :
    act K n m a σ P = Q ↔
      ∀ v, v ∈ P.val ↔ (fun i => σ (v i)) ∈ Q.val := by
  rw [← (read K n m a).injective.eq_iff,act_read,Subtype.ext_iff]
  change conjugatePlane σ P.val = Q.val ↔ _
  constructor
  · intro eq v
    rw [← eq,mem_conjugatePlane]
    simp
  intro h
  ext v
  rw [mem_conjugatePlane,h]
  simp

def counts (P : Raw K n m a) : List ℕ :=
  ((List.range k).map fun t =>
    Nat.card {Q : Raw K n m a // finrank (E K ι n) ↥(P.val ⊓ Q.val) = k-(t+1)}).filter
      (fun c => 0 < c)

def ordered {Ω : Type} (k : ℕ) (d : Ω → Ω → ℤ) (x : Ω) : List ℕ :=
  ((List.range k).map fun t : ℕ =>
    Nat.card {y : Ω // d x y = (t : ℤ) + 1}).filter (fun c => 0 < c)

theorem bins {Ω : Type} (d : Ω → Ω → ℤ) (e : Raw K n m a ≃ Ω)
    (isom : ∀ P Q, d (e P) (e Q) =
      (k : ℤ) - finrank (E K ι n) ↥(P.val ⊓ Q.val)) (P : Raw K n m a) :
    counts P = ordered k d (e P) := by
  apply congrArg (List.filter (fun c : ℕ => decide (0 < c)))
  apply List.map_congr_left
  intro t ht
  have bound := List.mem_range.mp ht
  apply Nat.card_congr
  refine e.subtypeEquiv (fun Q => ?_)
  rw [isom]
  omega

theorem intersection_bound (P Q : Raw K n m a) :
    finrank (E K ι n) ↥(P.val ⊓ Q.val) ≤ k ∧
      (finrank (E K ι n) ↥(P.val ⊓ Q.val) = k ↔ P = Q) :=
  ⟨(Submodule.finrank_mono inf_le_left).trans_eq P.prop.1,
    (first_eq_iff (read K n m a P) (read K n m a Q)).trans (read K n m a).injective.eq_iff⟩

def lift (K : Type) [Field K] (a : ι → Fin k → ℕ) (hn : n = k+m) :
    GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n)) ≃ Raw K n m a :=
  (fieldLifts (generic_rows K n m a) hn).trans (read K n m a).symm

theorem lift_action (σ : Gal K ι n) (hn : n = k+m)
    (z : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :
    lift K a hn (incidenceAction K n m a σ z) = act K n m a σ (lift K a hn z) := by
  apply (read K n m a).injective
  rw [act_read,lift,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact incidence_equivariant K a hn σ z

theorem lift_plane (hn : n = k+m) (z : GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))) :
    (lift K a hn z).val = underlying (universalRows K n a m) m z.val := by
  rw [← read_val,lift,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact fieldLifts_apply _ _ z

variable [CharZero K] [Fintype ι]

theorem raw_order (K : Type) [Field K] [CharZero K] (a : ι → Fin k → ℕ)
    (hn : n = k+m) (rows : ∀ i, Antitone (a i)) (bound : ∀ i j, a i j ≤ m)
    (area : ∑ i, ∑ j, a i j = k*m) :
    Finite (Raw K n m a) ∧
    (∀ σ P Q, act K n m a σ P = Q ↔
      ∀ v, v ∈ P.val ↔ (fun i => σ (v i)) ∈ Q.val) ∧
    (∀ z, (lift K a hn z).val = underlying (universalRows K n a m) m z.val) ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L)
      (ar : ι → Arrows n L) (r : VectorZ ι n) (e : Raw K n m a ≃ Fiber ar r),
      Problem K ar r ∧
      SameAction (act K n m a) (action K ar r) e ∧
      SameAction (incidenceAction K n m a) (action K ar r) ((lift K a hn).trans e) ∧
      (∀ P Q, rk ((e P).val ⊓ (e Q).val) none =
        finrank (E K ι n) ↥(P.val ⊓ Q.val)) ∧
      (∀ P Q, dist₀ (e P) (e Q) = (k : ℤ) - finrank (E K ι n) ↥(P.val ⊓ Q.val)) ∧
      (∀ X Y, dist₀ X Y = 0 ↔ X = (Y : Fiber ar r)) ∧
      (∀ X Y : Fiber ar r, X ≠ Y → 0 < dist₀ X Y ∧ dist₀ X Y ≤ k) ∧
      (∀ P, counts P = ordered k dist₀ (e P)) := by
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  let r := ranks (heights s) k
  have q : Problem K ar r := ⟨hi,euler_shape s⟩
  let e : Raw K n m a ≃ Fiber ar r := (read K n m a).trans u.equiv
  have iso : SameAction (act K n m a) (action K ar r) e :=
    (SameAction.of_equivariant (e := read K n m a) (fun σ P => act_read σ P)).trans u.same
  have mark : SameAction (incidenceAction K n m a) (act K n m a) (lift K a hn) :=
    SameAction.of_equivariant (fun σ z => lift_action σ hn z)
  have geom (P Q) : dist₀ (e P) (e Q) =
      (k : ℤ) - finrank (E K ι n) ↥(P.val ⊓ Q.val) :=
    u.central (read K n m a P) (read K n m a Q)
  refine ⟨e.finite_iff.mpr q.finite,act_iff,lift_plane hn,L,inferInstance,inferInstance,
    inferInstance,ar,r,e,q,iso,mark.trans iso,fun P Q =>
      u.center (read K n m a P) (read K n m a Q),geom,?_,?_,bins dist₀ e geom⟩
  · intro X Y
    obtain ⟨P,rfl⟩ := e.surjective X
    obtain ⟨Q,rfl⟩ := e.surjective Y
    rw [geom,e.injective.eq_iff,← (intersection_bound P Q).2]
    omega
  intro X Y
  obtain ⟨P,rfl⟩ := e.surjective X
  obtain ⟨Q,rfl⟩ := e.surjective Y
  rw [geom,Ne,e.injective.eq_iff,← (intersection_bound P Q).2]
  have := (intersection_bound P Q).1
  omega

#check raw_order
#print axioms raw_order
open ThreePlane.Exchange.Wreath

/-- Compare two independent conventions. Enumerating all integer radii and removing
zero counts gives the same list as sorting the occurring off-diagonal distances. -/
theorem order_distribution {Ω : Type} [Finite Ω] (d : Ω → Ω → ℤ)
    (zero : ∀ X Y, d X Y = 0 ↔ X = Y)
    (bounded : ∀ X Y, X ≠ Y → 0 < d X Y ∧ d X Y ≤ k) (x : Ω) :
    ordered k d x = distribution d x := by
  let bin (r : ℤ) := Nat.card {y : Ω // d x y = r}
  let radii := (List.range k).map fun t : ℕ => (t : ℤ) + 1
  have eq : ordered k d x = (radii.map bin).filter (fun c => 0 < c) := by
    rw [show radii = (List.range k).map (fun t : ℕ => (t : ℤ)+1) from rfl,List.map_map]
    rfl
  rw [eq,List.filter_map,distribution]
  apply congrArg (List.map bin)
  have sort : (radii.filter ((fun c : ℕ => decide (0 < c)) ∘ bin)).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    apply List.Pairwise.filter
    rw [show radii = (List.range k).map (fun t : ℕ => (t : ℤ)+1) from rfl,List.pairwise_map]
    exact List.pairwise_lt_range.imp fun lt => by omega
  apply sort.eq_of_mem_iff (distances_strict _ _)
  intro r
  rw [List.mem_filter,distances_mem,(zero x x).mpr rfl]
  have occ : ((fun c : ℕ => decide (0 < c)) ∘ bin) r = true ↔ ∃ y, d x y = r := by
    rw [Function.comp_apply,decide_eq_true_eq]
    unfold bin
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨⟨y⟩,_⟩ => ⟨y.val,y.prop⟩,fun ⟨y,h⟩ => ⟨⟨⟨y,h⟩⟩,inferInstance⟩⟩
  rw [occ,show radii = (List.range k).map (fun t : ℕ => (t : ℤ)+1) from rfl,List.mem_map]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,h⟩
    exact ⟨by omega,h⟩
  rintro ⟨ne,y,rfl⟩
  obtain ⟨pos,cap⟩ := bounded x y (fun e => ne ((zero _ _).mpr e))
  exact ⟨⟨(d x y).toNat-1,List.mem_range.mpr (by omega),by omega⟩,y,rfl⟩

theorem raw_decode [IsAlgClosed K] (s : Shape a n m) (P : Raw K n m a) :
    ∃ xs, decodeCounts (counts P) = some xs ∧
      Tower (act K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      (∀ Q : Raw K n m a, counts Q = towerCounts xs) ∧
      Nat.card (Raw K n m a) = (counts P).sum + 1 := by
  obtain ⟨_,_,_,L,_,_,_,ar,r,e,q,same,actual,_,_,zero,bounds,bins⟩ :=
    raw_order K a s.size s.rows s.bound s.area
  have := q.finite
  have pos := Nat.card_pos_iff.mpr (show Nonempty (Fiber ar r) ∧ Finite (Fiber ar r)
    from ⟨⟨e P⟩,q.finite⟩)
  obtain ⟨xs,z,num,steps⟩ := q.numbering pos
  have all (Q : Raw K n m a) : counts Q = towerCounts xs :=
    (bins Q).trans ((order_distribution dist₀ zero bounds _).trans
      (num.distribution dist₀_invariant steps _))
  have tower := num.tower.transfer same.symm
  exact ⟨xs,by rw [all,tower.decodeCounts],tower,num.tower.transfer actual.symm,
    all,by rw [all,tower.card_of_counts]⟩

#check raw_decode
#print axioms raw_decode
end ExplicitDistanceAudit

namespace ExplicitRecoveryAudit

open Module Equiv ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Duality
  ThreePlane.Exchange ThreePlane.Exchange.Letters ThreePlane.Exchange.Wreath
  ThreePlane.Place


variable {K L ι κ : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Field L] [CharZero L] [IsAlgClosed L] [Fintype ι] [Fintype κ]
  {k n m l d c : ℕ} {a : ι → Fin k → ℕ} {b : κ → Fin l → ℕ}

def RawMatch (K L : Type) [Field K] [Field L] (n m d c : ℕ)
    (a : ι → Fin k → ℕ) (b : κ → Fin l → ℕ) : Prop :=
  ∃ f : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell L κ d) b c),
  ∀ x y z w : ↥(solutions (geometricCell K ι n) a m),
    (finrank (Generic K ι n) ↥(x.val ⊓ y.val) = finrank (Generic K ι n) ↥(z.val ⊓ w.val) ↔
    finrank (Generic L κ d) ↥((f x).val ⊓ (f y).val) =
      finrank (Generic L κ d) ↥((f z).val ⊓ (f w).val))

omit [IsAlgClosed K] [IsAlgClosed L] in
theorem raw_pair_iff (s : Shape a n m) (t : Shape b d c) :
    RawMatch K L n m d c a b ↔
    ∃ f, PairData (geometricAction K n m a) (geometricAction L d c b) f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun x y z w => (orbit_iff_center s x y z w).trans
      ((h x y z w).trans (orbit_iff_center t _ _ _ _).symm)⟩
  rintro ⟨f,h⟩
  exact ⟨f,fun x y z w => (orbit_iff_center s x y z w).symm.trans
    ((h x y z w).trans (orbit_iff_center t _ _ _ _))⟩

theorem raw_alternatives (s : Shape a n m) (t : Shape b d c)
    (hd : 0 < genericDegree K n m a) (he : 0 < genericDegree L d c b) :
    ∃ xs ys,
      Tower (incidenceAction K n m a) xs ∧ Tower (incidenceAction L d c b) ys ∧
      (RawMatch K L n m d c a b ↔ expandSix xs = expandSix ys) ∧
      Nat.card {zs // Alternative (geometricAction K n m a) zs} =
        2 ^ ambiguityCount (expandSix xs) := by
  obtain ⟨xs,u⟩ := (schubert_full s hd).1.tower
  obtain ⟨ys,v⟩ := (schubert_full t he).1.tower
  exact ⟨xs,ys,(incidence_tower_iff K s).mpr u,(incidence_tower_iff L t).mpr v,
    (raw_pair_iff s t).trans (u.pairData_iff v),u.alternative_count⟩

theorem raw_with_order (s : Shape a n m) (t : Shape b d c)
    (hd : 0 < genericDegree K n m a) (he : 0 < genericDegree L d c b) :
    (∃ e, SameAction (geometricAction K n m a) (geometricAction L d c b) e) ↔
    RawMatch K L n m d c a b ∧
      imageOrder (geometricAction K n m a) = imageOrder (geometricAction L d c b) := by
  rw [raw_pair_iff s t]
  exact (schubert_full s hd).1.same_iff_pairs_order (schubert_full t he).1

theorem support_resolution (s : Shape a n m) (t : Shape b d c)
    (hd : 0 < genericDegree K n m a) (he : 0 < genericDegree L d c b) :
    (∃ e, SameAction (incidenceAction K n m a) (incidenceAction L d c b) e) ↔
     ∃ f, PartitionData (incidenceAction K n m a) (incidenceAction L d c b) f :=
  (schubert_full s hd).2.same_iff_partitionData (schubert_full t he).2

#check raw_pair_iff
#print axioms raw_pair_iff
#check raw_alternatives
#print axioms raw_alternatives
#check raw_with_order
#print axioms raw_with_order
#check support_resolution
#print axioms support_resolution

end ExplicitRecoveryAudit

/- Independent audit of the labeled rank criterion.
   This consumer spells out the flag field, columns, pointwise action,
   incidence lifts and both numbers on the labeled points. -/
namespace ExplicitLabelAudit

open Equiv Module ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange

variable {K L ι : Type} [Field K] [Field L] {n k m : ℕ} {a : ι → Fin k → ℕ}
  {ar : ι → Arrows n L} {r : VectorZ ι n}

def Test {A D : Type} (d : A → A → D) (t : A → A → A → D) (p : Perm A) : Prop :=
  (∀ X Y, d (p X) (p Y) = d X Y) ∧
    ∀ X Y Z, d X Y = d X Z → d X Y = d Y Z → t (p X) (p Y) (p Z) = t X Y Z

def pair (X Y : Fiber ar r) := rk (X.val ⊓ Y.val) none
def third (X Y Z : Fiber ar r) := rk (X.val ⊓ Y.val ⊓ Z.val) none

theorem two_shift [Fintype ι] [CharZero K] [Algebra K L] [IsAlgClosed L]
    (q : Problem K ar r) {X Y U V : Fiber ar r} (eq : pair X Y = pair U V) :
    Exchange.shift X.val Y.val = Exchange.shift U.val V.val := by
  apply q.gap
  rw [Exchange.shift,Exchange.shift,X.prop.2,U.prop.2,Pi.sub_apply,Pi.sub_apply]
  exact congrArg (r none - ·) eq

/-- Direct check taking just central entries as input, with no prior
knowledge of the arm data or the triple orbit. -/
theorem central [Fintype ι] [CharZero K] [Algebra K L] [IsAlgClosed L]
    (q : Problem K ar r) {X Y Z U V W : Fiber ar r}
    (xy : pair X Y = pair U V) (xz : pair X Z = pair U W) (yz : pair Y Z = pair V W)
    (isos : pair X Y = pair X Z) (eq : third X Y Z = third U V W) :
    rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ W.val) :=
  q.isosceles_rk (b := Exchange.shift X.val Y.val) (c := Exchange.shift Y.val Z.val)
    rfl (two_shift q isos.symm) rfl (two_shift q xy.symm)
    (two_shift q (isos.trans xz).symm) (two_shift q yz.symm) eq

theorem necessary [Algebra K L] (g : fixing K ar) :
    Test pair third (Exchange.action K ar r g) := by
  constructor
  · intro X Y
    rw [pair,pair,action_val,action_val,← map_inf,rk_move]
  intro X Y Z _ _
  rw [third,third,action_val,action_val,action_val,← map_inf,← map_inf,rk_move]

def two {A E : Type} [Field E] (V : A → Submodule E (Fin n → E)) (X Y : A) :=
  finrank E ↥(V X ⊓ V Y)

def three {A E : Type} [Field E] (V : A → Submodule E (Fin n → E)) (X Y Z : A) :=
  finrank E ↥(V X ⊓ V Y ⊓ V Z)

variable [Fintype ι]

theorem transport [CharZero K] [IsAlgClosed K] [Algebra K L] [IsAlgClosed L]
    {A E G : Type} [Group G] [Field E] (ρ : G →* Perm A)
    (V : A → Submodule E (Fin n → E)) (e : A ≃ Fiber ar r)
    (same : SameAction ρ (Exchange.action K ar r) e)
    (d : ∀ X Y, pair (e X) (e Y) = (two V X Y : ℤ))
    (t : ∀ X Y Z, third (e X) (e Y) (e Z) = (three V X Y Z : ℤ))
    (q : Problem K ar r)
    (p : Perm A) :
    (∃ g, ρ g = p) ↔ Test (two V) (three V) p := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨h,move⟩ := same.forward g
    constructor
    · intro X Y
      have eq := (necessary h (r := r)).1 (e X) (e Y)
      rw [← move,← move,d,d] at eq
      exact Int.ofNat_inj.mp eq
    intro X Y Z a b
    have eq := (necessary h).2 (e X) (e Y) (e Z) (by rw [d,d,a]) (by rw [d,d,b])
    rw [← move,← move,← move,t,t] at eq
    exact Int.ofNat_inj.mp eq
  intro test
  by_cases pos : Nonempty A
  · have size : 0 < Nat.card (Fiber ar r) := Nat.card_pos_iff.mpr
      ⟨pos.map e,q.finite⟩
    let F := e.permCongr p
    have move (X) : F (e X) = e (p X) := by simp [F]
    have ok : Test pair third F := by
      constructor
      · intro X Y
        obtain ⟨x,rfl⟩ := e.surjective X
        obtain ⟨y,rfl⟩ := e.surjective Y
        rw [move,move,d,d,test.1]
      intro X Y Z u v
      obtain ⟨x,rfl⟩ := e.surjective X
      obtain ⟨y,rfl⟩ := e.surjective Y
      obtain ⟨z,rfl⟩ := e.surjective Z
      rw [d,d] at u v
      rw [move,move,move,t,t,test.2 x y z (Int.ofNat_inj.mp u) (Int.ofNat_inj.mp v)]
    obtain ⟨h,hh⟩ := (q.rankTable size F).mpr ok
    obtain ⟨g,hg⟩ := same.backward h
    refine ⟨g,Perm.ext fun X => e.injective ?_⟩
    rw [hg,hh,move]
  exact ⟨1,Perm.ext fun x => (pos ⟨x⟩).elim⟩

theorem slots (ι : Type) (n : ℕ) : strictIndices ι n = {t : ι × Fin n × Fin n | t.2.1 < t.2.2} := rfl
abbrev Slot (ι : Type) (n : ℕ) := ↥(strictIndices ι n)
abbrev R (K ι : Type) [Field K] (n : ℕ) := MvPolynomial (Slot ι n) K
abbrev F (K ι : Type) [Field K] (n : ℕ) := FractionRing (R K ι n)
abbrev E (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (F K ι n)
abbrev GroupOf (K ι : Type) [Field K] (n : ℕ) := E K ι n ≃ₐ[F K ι n] E K ι n

def col (K ι : Type) [Field K] (n : ℕ) (i : ι) (j r : Fin n) : E K ι n :=
  if h : j < r then algebraMap (R K ι n) (E K ι n) (MvPolynomial.X ⟨(i,j,r),h⟩)
  else if j = r then 1 else 0

theorem col_eq (K ι : Type) [Field K] (n : ℕ) :
    col K ι n = fun i => ⇑(geometricCell K ι n i) := by
  funext i j r
  by_cases h : j < r
  · rw [col,dite_eq_left h,geometricCell,cellFrame,basisOfColumns_coe,lower,
      ite_eq_left h,cellOver_strict _ _ ⟨(i,j,r),h⟩]
    exact IsScalarTower.algebraMap_apply _ (F K ι n) _ _
  rw [col,dite_eq_right h,geometricCell,cellFrame,basisOfColumns_coe,lower,ite_eq_right h]

abbrev Planes (K : Type) [Field K] (m : ℕ) (a : ι → Fin k → ℕ)
    (c : ι → Fin n → Fin n → E K ι n) :=
  {P : Submodule (E K ι n) (Fin n → E K ι n) // finrank (E K ι n) P = k ∧
    ∀ i j, j.val + 1 ≤ finrank (E K ι n) ↥(P ⊓ Submodule.span (E K ι n)
      (c i '' {t : Fin n | t.val < m + (j.val + 1) - a i j}))}

def AllRanks {A D : Type} [Field D] (V : A → Submodule D (Fin n → D)) (p : Perm A) :=
  ∀ S : Set A, finrank D ↥(⨅ i ∈ S, V (p i)) = finrank D ↥(⨅ i ∈ S, V i)

theorem implies_test {A D : Type} [Field D] {V : A → Submodule D (Fin n → D)}
    {p : Perm A} (h : AllRanks V p) : Test (two V) (three V) p := by
  constructor
  · intro x y
    have hp := h {x,y}
    rw [iInf_pair (f := fun x => V (p x)),iInf_pair (f := V)] at hp
    exact hp
  intro x y z _ _
  have hp := h {x,y,z}
  rw [iInf_insert (f := fun x => V (p x)),iInf_insert (f := V),
    iInf_pair (f := fun x => V (p x)),iInf_pair (f := V),← inf_assoc,← inf_assoc] at hp
  exact hp

theorem all_of_field {A D B : Type} [Field D] [Field B] [Algebra B D]
    (σ : D ≃ₐ[B] D) {V : A → Submodule D (Fin n → D)}
    {p : Perm A} (h : ∀ X, conjugatePlane σ (V X) = V (p X)) : AllRanks V p := by
  intro S
  have eq : (⨅ i ∈ S, V (p i)) = conjugatePlane σ (⨅ i ∈ S, V i) := by
    ext x
    simp only [← h,Submodule.mem_iInf,mem_conjugatePlane]
  rw [eq,conjugatePlane_eq_fieldImage,fieldImage_finrank]

omit [Fintype ι] in
theorem move_iff (σ : GroupOf K ι n)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    geometricAction K n m a σ P = Q ↔
      ∀ v, v ∈ P.val ↔ (fun j => σ (v j)) ∈ Q.val := by
  rw [Subtype.ext_iff]
  change conjugatePlane σ P.val = Q.val ↔ _
  constructor
  · intro h v
    rw [← h,mem_conjugatePlane]
    simp
  intro h
  ext v
  rw [mem_conjugatePlane,h]
  simp

open AlgebraicGeometry CategoryTheory

abbrev Lifts (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {X : Spec ↧(E K ι n) ⟶ family (universalRows K n a m) m //
    X ≫ projection (universalRows K n a m) m =
      Spec.map (CommRingCat.ofHom (algebraMap (R K ι n) (E K ι n)))}

def atLift (X : Lifts K n m a) := underlying (universalRows K n a m) m X.val

omit [Fintype ι] in
theorem scheme_iff (σ : GroupOf K ι n) (p : Perm (Lifts K n m a)) :
    incidenceAction K n m a σ = p ↔
      ∀ X, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.val = (p X).val :=
  ⟨fun h X => congrArg Subtype.val (DFunLike.congr_fun h X),
    fun h => Perm.ext (fun X => Subtype.ext (h X))⟩

/-- A single equivalence on all points, then the labeled membership test on
both the planes and the lifts. This result consumes the packet implication
directly and is independent of any final public rank-table wrapper. -/
theorem raw [CharZero K] [IsAlgClosed K]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k*m) :
    let A := Planes K m a (col K ι n)
    let V : A → Submodule (E K ι n) (Fin n → E K ι n) := Subtype.val
    let W : Lifts K n m a → Submodule (E K ι n) (Fin n → E K ι n) := atLift
    Finite A ∧ (∃ e : Lifts K n m a ≃ A, ∀ X, V (e X) = W X) ∧
    (∀ p : Perm A,
      (Test (two V) (three V) p ↔ ∃ σ : GroupOf K ι n, ∀ X v,
        v ∈ V X ↔ (fun j => σ (v j)) ∈ V (p X)) ∧
      (Test (two V) (three V) p ↔ AllRanks V p)) ∧
    (∀ p : Perm (Lifts K n m a),
      (Test (two W) (three W) p ↔ ∃ σ : GroupOf K ι n, ∀ X,
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.val = (p X).val) ∧
      (Test (two W) (three W) p ↔ AllRanks W p)) := by
  rw [col_eq]
  have shape : Shape a n m := ⟨hn,rows,bound,area⟩
  obtain ⟨L,_,_,_,ar,free,u,t⟩ := packet_bridge_three K shape
  have q : Problem K ar (ranks (heights shape) k) := ⟨free,euler_shape shape⟩
  let V : ↥(solutions (geometricCell K ι n) a m) → Submodule (E K ι n) (Fin n → E K ι n) :=
    Subtype.val
  let W : Lifts K n m a → Submodule (E K ι n) (Fin n → E K ι n) := atLift
  let e := fieldLifts (generic_rows K n m a) hn
  have plane (X : Lifts K n m a) : V (e X) = W X := fieldLifts_apply _ _ X
  have same : SameAction (incidenceAction K n m a) (geometricAction K n m a) e :=
    SameAction.of_equivariant (incidence_equivariant K a hn)
  have left := transport (geometricAction K n m a) V u.equiv u.same u.center t q
  have right := transport (incidenceAction K n m a) W (e.trans u.equiv) (same.trans u.same)
    (fun X Y => by
      change pair (u.equiv (e X)) (u.equiv (e Y)) = _
      rw [show pair _ _ = (two V (e X) (e Y) : ℤ) from u.center (e X) (e Y),two,two,plane,plane])
    (fun X Y Z => by
      change third (u.equiv (e X)) (u.equiv (e Y)) (u.equiv (e Z)) = _
      rw [show third _ _ _ = (three V (e X) (e Y) (e Z) : ℤ) from t (e X) (e Y) (e Z),
        three,three,plane,plane,plane]) q
  refine ⟨(geometric_cell_finite K shape).1,⟨e,plane⟩,fun p => ?_,fun p => ?_⟩
  · constructor
    · refine (left p).symm.trans (exists_congr fun σ => ?_)
      exact ⟨fun h X => (move_iff σ X (p X)).mp (DFunLike.congr_fun h X),
        fun h => Perm.ext fun X => (move_iff σ X (p X)).mpr (h X)⟩
    refine ⟨fun h => ?_,implies_test⟩
    obtain ⟨σ,hσ⟩ := (left p).mpr h
    exact all_of_field σ fun X => congrArg Subtype.val (DFunLike.congr_fun hσ X)
  refine ⟨(right p).symm.trans (exists_congr fun σ => scheme_iff σ p),
    fun h => ?_,implies_test⟩
  obtain ⟨σ,hσ⟩ := (right p).mpr h
  refine all_of_field σ (V := W) fun X => ?_
  rw [← plane,← plane,← hσ]
  exact congrArg Subtype.val (incidence_equivariant K a hn σ X).symm

#check central
#check transport
#check raw
#print axioms central
#print axioms transport
#print axioms raw

end ExplicitLabelAudit

/- A second check follows actual expression dependencies from the consumer and
the public theorems. It bypasses the module axiom-summary cache. -/
open Lean in
run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  let mut todo : Array Name := #[``ExplicitDistanceAudit.raw_order,
    ``ExplicitDistanceAudit.raw_decode,
    ``ExplicitRecoveryAudit.raw_pair_iff,
    ``ExplicitRecoveryAudit.raw_alternatives,
    ``ExplicitRecoveryAudit.raw_with_order,
    ``ExplicitRecoveryAudit.support_resolution,
    ``ExplicitLabelAudit.central,
    ``ExplicitLabelAudit.transport,
    ``ExplicitLabelAudit.raw,
    ``ExplicitFlagAudit.realization,
    ``ExplicitFlagAudit.unrestricted, ``ExplicitFlagAudit.exact_list,
    ``ExplicitFlagAudit.classification, ``ExplicitFlagAudit.raw, ``ExplicitFlagAudit.primitive,
    ``ThreePlane.Place.schubert_primitive, ``ThreePlane.Place.schubert_primitive_iff,
    ``ThreePlane.Place.primitive_parameters, ``ThreePlane.Exchange.Problem.reduce,
    ``ThreePlane.Exchange.Reduction.dichotomy, ``ThreePlane.Exchange.Problem.pair_center,
    ``ThreePlane.Exchange.Problem.primitive_model, ``ThreePlane.Exchange.supported_cuts,
    ``ExplicitFlagAudit.audit, ``ExplicitFlagAudit.all_presentations,
    ``ThreePlane.Place.schubert_symmetric_min, ``ThreePlane.Place.symmetric_iff_twice,
    ``ThreePlane.Place.incidence_symmetric_iff_twice,
    ``ThreePlane.Place.classify_schubert, ``ThreePlane.Profile.orbit_iff_center,
    ``ThreePlane.Profile.centers_iff, ``ThreePlane.Profile.bounded_iff,
    ``ThreePlane.Profile.orbit_count, ``ThreePlane.Profile.rank_bound,
    ``ThreePlane.Profile.invariant_matrices_commute, ``ThreePlane.Profile.centers_gap,
    ``ThreePlane.Place.schubert_symmetric_min_arithmetic,
    ``ThreePlane.Place.schubert_symmetric_three_flags, ``ThreePlane.Profile.centers_single,
    ``ThreePlane.Place.schubert_symmetric_staircase, ``ThreePlane.Profile.far_gap_three,
    ``ThreePlane.Blocks.rational_test, ``ThreePlane.Blocks.blockOrder,
    ``ThreePlane.Blocks.primitive_iff, ``ThreePlane.Blocks.primitive_arithmetic,
    ``ThreePlane.Blocks.invariant_chain, ``ThreePlane.Blocks.small_chain,
    ``ThreePlane.Tables.rational_test, ``ThreePlane.Tables.enumeration_iff,
    ``ThreePlane.Tables.necessary, ``ThreePlane.Tables.preserves_blocks,
    ``ThreePlane.Profile.disjoint_iff_staircase,
    ``ThreePlane.Profile.Tile.nonempty_of_packing,
    ``ThreePlane.Profile.cutting_bound,
    ``ThreePlane.Profile.Gr510.disjoint_pair,
    ``ThreePlane.Exchange.Problem.component,
    ``ThreePlane.Exchange.Problem.complete_drop,
    ``ThreePlane.Exchange.Problem.noncomplete_drop,
    ``ThreePlane.Exchange.Problem.decrease,
    ``ThreePlane.Exchange.Problem.noncomplete_full,
    ``ThreePlane.Exchange.Problem.full_of_isolated,
    ``ThreePlane.Exchange.Problem.recursive_of_signed,
    ``ThreePlane.Exchange.Problem.full_iff_chain,
    ``ThreePlane.Exchange.Problem.obstruction,
    ``ThreePlane.Place.schubert_obstruction,
    ``ThreePlane.Exchange.Wreath.full_iff,
    ``ThreePlane.Exchange.Wreath.Signed.exact,
    ``ThreePlane.Exchange.Wreath.recursive_lift,
    ``ThreePlane.Exchange.Wreath.full_reorder,
    ``ThreePlane.Exchange.Four.realize,
    ``ThreePlane.Exchange.Four.family,
    ``ThreePlane.Exchange.Four.primitive_iff,
    ``ThreePlane.Exchange.Four.primitive_realization,
    ``ThreePlane.Exchange.Problem.arrow_generation,
    ``ThreePlane.Exchange.Problem.inertia_square,
    ``ThreePlane.Exchange.Problem.exists_inertia_involution,
    ``ThreePlane.Exchange.Problem.inertia_shift,
    ``ThreePlane.Exchange.Problem.inertia_signed,
    ``ThreePlane.Exchange.Problem.inertia_pair_orbit,
    ``ThreePlane.Exchange.Problem.balanced_symmetric,
    ``ThreePlane.Exchange.Problem.balanced_primitive,
    ``ThreePlane.Exchange.Problem.nontrivial_quotient,
    ``ThreePlane.Exchange.Problem.clique_representative,
    ``ThreePlane.Exchange.CliqueMap.signed_of_inertia,
    ``ThreePlane.Exchange.Obstruction.horizontal,
    ``ThreePlane.Place.schubert_middle,
    ``ThreePlane.Place.schubert_uncut,
    ``ThreePlane.Place.schubert_recursive_iff_full,
    ``ThreePlane.Place.schubert_horizontal,
    ``ThreePlane.Exchange.Branch.Duo.flat_or_rev,
    ``ThreePlane.Exchange.Branch.Duo.coherent,
    ``ThreePlane.Exchange.Branch.Core.residual,
    ``ThreePlane.Exchange.Branch.Core.nonzero_all,
    ``ThreePlane.Exchange.Wreath.Signed.color_stage,
    ``ThreePlane.Exchange.Obstruction.star_obstruction,
    ``ThreePlane.Exchange.Obstruction.disjoint_impossible,
    ``ThreePlane.Exchange.Obstruction.rigid_general_constant,
    ``ThreePlane.Exchange.Realize.Regular.decompose,
    ``ThreePlane.Exchange.Realize.FourExtension.realize,
    ``ThreePlane.Exchange.Realize.radical_read,
    ``ThreePlane.Exchange.Realize.independent_of_pullbacks,
    ``ThreePlane.Exchange.Realize.independent_square_classes,
    ``ThreePlane.Place.schubert_recursive,
    ``ThreePlane.Place.schubert_full_iff,
    ``ThreePlane.Place.schubert_full_small,
    ``ThreePlane.Exchange.Problem.recursive,
    ``ThreePlane.Exchange.vertical_exists,
    ``ThreePlane.Exchange.VerticalExists.in_clique,
    ``ThreePlane.Exchange.Problem.complete_drop_euler,
    ``ThreePlane.Exchange.PacketChart.split_exists,
    ``ThreePlane.Exchange.PacketChart.exposed,
    ``ThreePlane.Exchange.PacketChart.exposed_inertia,
    ``ThreePlane.Exchange.PacketChart.horizontal_label,
    ``ThreePlane.Exchange.PacketChart.vertical_inertia,
    ``ThreePlane.Exchange.PacketChart.lift_label_inertia,
    ``ThreePlane.Exchange.Block.Chart.inertia_perp,
    ``ThreePlane.Exchange.Residual.At.projections,
    ``ThreePlane.Exchange.Residual.common_projection,
    ``ThreePlane.Exchange.Residual.amalgamate,
    ``ThreePlane.Exchange.Residual.refine_center,
    ``ThreePlane.Exchange.Residual.Collision.projection,
    ``ThreePlane.Exchange.Residual.rational_projection,
    ``ThreePlane.Exchange.Residual.selected_label,
    ``ThreePlane.Exchange.Residual.proper_horizontal,
    ``ThreePlane.Exchange.Residual.LinearMotions.rational,
    ``ThreePlane.Exchange.Obstruction.RankTest.mutual_impossible,
    ``ThreePlane.Exchange.Realize.four_independent,
    ``ThreePlane.Place.schubert_full_of_rank,
    ``ThreePlane.Exchange.Problem.mixed_flat,
    ``ThreePlane.Exchange.Problem.generatorData,
    ``ThreePlane.Exchange.Problem.complete_generators,
    ``ThreePlane.Exchange.PacketChart.orientation,
    ``ThreePlane.Exchange.PacketChart.pair_regular,
    ``ThreePlane.Exchange.CutRegular.descend,
    ``ThreePlane.Exchange.Branch.Duo.tangent_rank,
    ``ThreePlane.Exchange.Branch.Duo.rank_divisor,
    ``ThreePlane.Exchange.Branch.Duo.rank_incidence,
    ``ThreePlane.Exchange.Branch.RankDivisor.ideal_eq,
    ``ThreePlane.Exchange.Obstruction.Position.choose,
    ``ThreePlane.Exchange.Obstruction.incompatible,
    ``ThreePlane.Exchange.Obstruction.ImageTest.mutual_impossible,
    ``ThreePlane.Exchange.Obstruction.SideTest.mutual_impossible,
    ``ThreePlane.Exchange.RankIncidence.toData,
    ``ThreePlane.Exchange.Problem.present,
    ``ThreePlane.Exchange.CliqueMap.full_of_rank,
    ``ThreePlane.Exchange.Problem.full_of_rank,
    ``ThreePlane.Exchange.Realize.four_extension,
    ``ThreePlane.Exchange.Realize.realize,
    ``ThreePlane.Exchange.Realize.realize_both,
    ``ThreePlane.Exchange.CutRegular.chart_irreducible,
    ``ThreePlane.Exchange.CutField.irreducible,
    ``ThreePlane.Exchange.Branch.Duo.rank_gradient,
    ``ThreePlane.Exchange.PacketChart.gradient_vanish,
    ``ThreePlane.Exchange.PacketChart.gradient_test,
    ``ThreePlane.Exchange.CutField.absolute,
    ``ThreePlane.Exchange.CutField.absolute_mixed,
    ``ThreePlane.Exchange.CutField.relative_ideal,
    ``ThreePlane.Exchange.PacketChart.mixed_matches,
    ``ThreePlane.Exchange.Branch.Duo.absolute_side,
    ``ThreePlane.Exchange.CutField.projective,
    ``ThreePlane.Exchange.CutField.separate_chain,
    ``ThreePlane.Exchange.CutField.universal_cross,
    ``ThreePlane.Exchange.CutField.transfer_prime,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.marked_data,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.marked_height,
    ``ThreePlane.Exchange.PacketChart.exterior_euler_of_flat,
    ``ThreePlane.Exchange.Block.Chart.velocity_inside,
    ``ThreePlane.Exchange.Block.Chart.velocity_outside,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.projective_inside,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.projective_outside,
    ``ThreePlane.Exchange.PacketChart.cut_inside,
    ``ThreePlane.Exchange.PacketChart.cut_outside,
    ``ThreePlane.Exchange.CutField.transfer_regular,
    ``ThreePlane.Exchange.CutRegular.regular_over,
    ``ThreePlane.Exchange.PacketChart.separate_crossing,
    ``ThreePlane.Exchange.PacketChart.marked_pair,
    ``ThreePlane.Exchange.Block.Chart.agree_fill,
    ``ThreePlane.Exchange.Block.Chart.Agrees.perturb,
    ``ThreePlane.Exchange.Block.Chart.perturb_all,
    ``ThreePlane.Exchange.Branch.FrameLaw.char_scale,
    ``ThreePlane.Exchange.Branch.FrameLaw.Stable.over_constants,
    ``ThreePlane.Exchange.Branch.FrameLaw.Stable.covariance,
    ``ThreePlane.Exchange.Branch.RankDivisor.covariance,
    ``ThreePlane.Exchange.Obstruction.Covariant.associated,
    ``ThreePlane.Exchange.Obstruction.Covariant.semi,
    ``ThreePlane.Exchange.Obstruction.Covariant.split,
    ``ThreePlane.Exchange.Obstruction.Covariant.weight_zero_of_extension,
    ``ThreePlane.Exchange.Obstruction.MixedAt.gradient,
    ``ThreePlane.Exchange.Obstruction.MixedAt.observation,
    ``ThreePlane.Exchange.Obstruction.kernel_test,
    ``ThreePlane.Exchange.Obstruction.image_test,
    ``ThreePlane.Exchange.CutField.conjugate_minors,
    ``ThreePlane.Exchange.Block.Chart.common,
    ``ThreePlane.Exchange.Block.Chart.pointed_eq,
    ``ThreePlane.Exchange.Block.Depends.of_mark,
    ``ThreePlane.Exchange.PacketChart.ordinary_coordinates,
    ``ThreePlane.Exchange.PacketChart.color_stable,
    ``ThreePlane.Exchange.PacketChart.color_specialize,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.depends_inside,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.depends_outside,
    ``ThreePlane.Exchange.Branch.exterior_not_solvable,
    ``ThreePlane.Exchange.PacketChart.ordinary_exterior,
    ``ThreePlane.Exchange.PacketChart.DivisorAt.exterior_dependent,
    ``ThreePlane.Exchange.Branch.Reservoir.exists_family,
    ``ThreePlane.Exchange.Branch.RankDivisor.at_left,
    ``ThreePlane.Exchange.Branch.RankDivisor.at_right,
    ``ThreePlane.Exchange.PacketChart.uniform_orientation,
    ``ThreePlane.Exchange.PacketChart.swap_divisor,
    ``ThreePlane.Exchange.PacketChart.short_pair,
    ``ThreePlane.Exchange.PacketChart.Comparison.ordinary,
    ``ThreePlane.Exchange.PacketChart.ShortPair.comparison,
    ``ThreePlane.Exchange.PacketChart.color_inside_depends,
    ``ThreePlane.Exchange.PacketChart.color_outside_depends,
    ``ThreePlane.Exchange.PacketChart.specialize_inside,
    ``ThreePlane.Exchange.PacketChart.specialize_outside,
    ``ThreePlane.Exchange.PacketChart.nearest_inside,
    ``ThreePlane.Exchange.PacketChart.nearest_outside,
    ``ThreePlane.Exchange.PacketChart.shorter_inside,
    ``ThreePlane.Exchange.PacketChart.shorter_outside,
    ``ThreePlane.Exchange.PacketChart.test_inside,
    ``ThreePlane.Exchange.PacketChart.test_outside,
    ``ThreePlane.Exchange.PacketChart.has_rank_inside,
    ``ThreePlane.Exchange.PacketChart.has_rank_outside,
    ``ThreePlane.Exchange.Problem.has_rank_incidence,
    ``ThreePlane.Exchange.rankConstruction,
    ``ThreePlane.Exchange.Problem.full,
    ``ThreePlane.Place.schubert_full,
    ``ThreePlane.Place.schubert_chain,
    ``ThreePlane.Place.schubert_occurs_iff,
    ``ThreePlane.Place.schubert_classification,
    ``ThreePlane.Exchange.Wreath.Exact.bottom,
    ``ThreePlane.Exchange.Wreath.Exact.pairRank_fibers,
    ``ThreePlane.Exchange.Wreath.Tower.unique,
    ``ThreePlane.Exchange.Wreath.Tower.classifies,
    ``ThreePlane.Exchange.Wreath.Tower.rank,
    ``ThreePlane.Exchange.Wreath.Tower.degree,
    ``ThreePlane.Exchange.Wreath.Tower.profile_bound,
    ``ThreePlane.Exchange.Wreath.Full.tower,
    ``ThreePlane.Exchange.Wreath.Full.unique_reading,
    ``ThreePlane.Exchange.Wreath.Full.tower_iff_reads,
    ``ThreePlane.Exchange.Wreath.Six.realizable,
    ``ThreePlane.Exchange.Wreath.realize_list,
    ``ThreePlane.Exchange.Wreath.Tower.pairData_iff,
    ``ThreePlane.Exchange.Wreath.Tower.pairPartitions_iff,
    ``ThreePlane.Exchange.Wreath.Tower.alternative_count,
    ``ThreePlane.Exchange.Wreath.Alternative.realizable,
    ``ThreePlane.Exchange.Wreath.Full.same_iff_partitionData,
    ``ThreePlane.Exchange.Wreath.Full.same_iff_pairs_order,
    ``ThreePlane.Exchange.Wreath.Tower.order,
    ``ThreePlane.Exchange.Wreath.Tower.expansion_order,
    ``ThreePlane.Exchange.Wreath.Exact.image_coordinates,
    ``ThreePlane.Exchange.Wreath.expandSix_order,
    ``ThreePlane.Exchange.Wreath.order_separates,
    ``ThreePlane.Exchange.Wreath.exchange_count,
    ``ThreePlane.Exchange.Wreath.base_count,
    ``ThreePlane.Exchange.Wreath.towerCounts_injective,
    ``ThreePlane.Exchange.Wreath.decodeCounts_eq_some_iff,
    ``ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff,
    ``ThreePlane.Exchange.Wreath.Tower.counts_classify,
    ``ThreePlane.Exchange.Wreath.Tower.decodeCounts,
    ``ThreePlane.Exchange.Wreath.decodeCounts_eq_none_iff_no_tower,
    ``ThreePlane.Exchange.Wreath.Exact.family_same,
    ``ThreePlane.Exchange.Wreath.Exact.order_step,
    ``ThreePlane.Exchange.Wreath.Exact.strict_exchanges,
    ``ThreePlane.Exchange.Wreath.Numbering.orbit,
    ``ThreePlane.Exchange.Wreath.Numbering.remove_step,
    ``ThreePlane.Exchange.Wreath.CutNumber.lift,
    ``ThreePlane.Exchange.Wreath.Numbering.ordered,
    ``ThreePlane.Exchange.Wreath.Numbering.counts,
    ``ThreePlane.Exchange.Wreath.Numbering.distribution,
    ``ThreePlane.Exchange.Wreath.tower_of_shape,
    ``ThreePlane.Exchange.Wreath.decode_flags,
    ``ThreePlane.Exchange.Wreath.decode_incidence,
    ``ThreePlane.Exchange.Wreath.decode_reading,
    ``ThreePlane.Exchange.Wreath.flagCounts_classify,
    ``ThreePlane.Exchange.Problem.stairs,
    ``ThreePlane.Exchange.Problem.compare_marks_of_offset,
    ``ThreePlane.Exchange.Problem.numbering,
    ``ThreePlane.Place.schubert_tower,
    ``ThreePlane.Place.schubert_recovery,
    ``ThreePlane.Exchange.Triple.stable_three,
    ``ThreePlane.Exchange.Triple.combined_excess,
    ``ThreePlane.Exchange.Triple.motion,
    ``ThreePlane.Exchange.Triple.excess_bound,
    ``ThreePlane.Exchange.Triple.lower_bound,
    ``ThreePlane.Exchange.Triple.upper_bound,
    ``ThreePlane.Exchange.Triple.formula,
    ``ThreePlane.Exchange.Triple.two_zeros,
    ``ThreePlane.Exchange.Triple.lower_zero,
    ``ThreePlane.Exchange.Triple.cross,
    ``ThreePlane.Exchange.Problem.isosceles_rk,
    ``ThreePlane.Exchange.Problem.triple_rk,
    ``ThreePlane.Exchange.packet_bridge_field,
    ``ThreePlane.Exchange.packet_bridge_three,
    ``ThreePlane.Exchange.Letters.Johnson.lift_corrected,
    ``ThreePlane.Exchange.Letters.Johnson.lift,
    ``ThreePlane.Exchange.Letters.Johnson.corner,
    ``ThreePlane.Exchange.Letters.Johnson.induced_iff,
    ``ThreePlane.Exchange.Letters.Johnson.Preserves.alternative,
    ``ThreePlane.Exchange.Letters.Johnson.mirror_outside,
    ``ThreePlane.Exchange.Triple.rigid_line,
    ``ThreePlane.Exchange.Triple.relative_zero,
    ``ThreePlane.Exchange.Triple.Lift.intertwine,
    ``ThreePlane.Exchange.Reduction.mark_iff,
    ``ThreePlane.Exchange.Reduction.triple_test,
    ``ThreePlane.Exchange.Reduction.triple_fix,
    ``ThreePlane.Exchange.Wreath.Anchors.descend,
    ``ThreePlane.Exchange.Wreath.Anchors.local_letter,
    ``ThreePlane.Exchange.Wreath.Numbering.lift_of_anchors,
    ``ThreePlane.Exchange.Reduction.mixed_corner,
    ``ThreePlane.Exchange.Reduction.triangle_at,
    ``ThreePlane.Exchange.Problem.anchors,
    ``ThreePlane.Exchange.Problem.rankTable,
    ``ThreePlane.Exchange.ByRanks.congr,
    ``ThreePlane.Exchange.AllIntersections.small,
    ``ThreePlane.Exchange.flag_rank_table,
    ``ThreePlane.Exchange.incidence_rank_table,
    ``ThreePlane.Place.schubert_rank_table,
    ``ThreePlane.Profile.Gr510.no_cut]
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  let mut project : NameSet := {}
  let mut count : Nat := 0
  let mut skipped : Nat := 0
  let roots := [`ThreeGlobal, `ThreeBridge, `ThreeFlags, `ThreeTest, `ThreePlane, `ThreeCover, `Schubert]
  let mut defined : NameSet := {}
  let mut unsafeKeys : NameSet := {}
  for src in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf src) do continue
    project := project.insert src
    for ci in data.constants do
      count := count + 1
      let name := ci.name
      if ci.isAxiom then throwError "Unexpected project axiom {name}"
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        unsafeKeys := unsafeKeys.insert name
        logInfo m!"Excluded by Lean replay filter {src} {name}. Unsafe {ci.isUnsafe}, partial {ci.isPartial}"
      if defined.contains name then logInfo m!"Repeated entry {name} in {src}"
      defined := defined.insert name
  let mut used : NameSet := {}
  while let some key := todo.back? do
    todo := todo.pop
    if seen.contains key then continue
    seen := seen.insert key
    let some ci := ker.find? key | throwError "No kernel record for {key}"
    if ci.isAxiom then ax := ax.insert key
    if let some id := env.getModuleIdxFor? key then
      let src := env.header.moduleNames[id.toNat]!
      if project.contains src then used := used.insert src
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for key in unsafeKeys do
    if seen.contains key then throwError "Unexpected unsafe or partial dependency {key}"
  logInfo m!"Imported project modules {project.size}, entries {count}, unique {defined.size}, unsafe or partial {skipped}"
  logInfo m!"Traversed {seen.size} constants, reaching {used.size} project modules. Axioms {ax.toList}"
  for key in ax do
    unless [`Classical.choice, `propext, `Quot.sound].contains key do
      throwError "Unexpected dependency {key}"
