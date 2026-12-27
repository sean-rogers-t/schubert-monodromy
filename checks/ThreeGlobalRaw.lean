import ThreeGlobal
import Lean.Util.FoldConsts
import Mathlib.Data.Fintype.Perm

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

namespace ExplicitTestAudit

open Module Equiv ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {Ω G D : Type} [Group G] [Field D] {n : ℕ}

def Pairs (V : Ω → Submodule D (Fin n → D)) (p : Perm Ω) : Prop :=
  ∀ x y, finrank D ↥(V (p x) ⊓ V (p y)) = finrank D ↥(V x ⊓ V y)

def EqualSides (V : Ω → Submodule D (Fin n → D)) (t : Ω × Ω × Ω) : Prop :=
  finrank D ↥(V t.1 ⊓ V t.2.1) = finrank D ↥(V t.1 ⊓ V t.2.2) ∧
    finrank D ↥(V t.1 ⊓ V t.2.1) = finrank D ↥(V t.2.1 ⊓ V t.2.2)

def measure (V : Ω → Submodule D (Fin n → D)) (p : Perm Ω) (t : Ω × Ω × Ω) :=
  finrank D ↥(V (p t.1) ⊓ V (p t.2.1) ⊓ V (p t.2.2))

/-- Every set of U triple tests leaves an entire cube of pair-preserving
candidates agreeing on all its comparisons with the identity. All vertices
are distinct modulo genuine permutations. -/
def Remaining (V : Ω → Submodule D (Fin n → D)) (real : Perm Ω → Prop) (m : ℕ) : Prop :=
  ∀ U : Finset (Ω × Ω × Ω), ∃ h : ℕ, m ≤ U.card + h ∧
    ∃ F : (Fin h → Bool) → Perm Ω,
      (∀ x, Pairs V (F x) ∧ ∀ t ∈ U, measure V (F x) t = measure V 1 t) ∧
      ∀ x y, real (F y * (F x)⁻¹) ↔ x = y

theorem remaining {B : Type} [Finite B] (V : Ω → Submodule D (Fin n → D))
    (real : Perm Ω → Prop) {f : pairRanks V → B → Bool}
    (onto : Function.Surjective f) (one : OneBit f (replyAt V))
    (mod : ∀ p q, f p = f q ↔ real (q.val * p.val⁻¹)) :
    Remaining V real (Nat.card B) := by
  classical
  let := Fintype.ofFinite B
  have tag (t) : ∃ R : Finset B, R.card ≤ 1 ∧
      ∀ p q, (∀ b ∈ R, f p b = f q b) → replyAt V t p = replyAt V t q := by
    rcases one t with x|⟨b,k⟩
    · exact ⟨∅,by simp,fun p q _ => x p q⟩
    exact ⟨{b},by simp,fun p q eq => k p q (eq b (Finset.mem_singleton_self _))⟩
  choose tags few same using tag
  intro U
  let R := (U.biUnion tags)ᶜ
  let e := Fintype.equivFin ↥R
  let mask := fun (x : Fin (Fintype.card ↥R) → Bool) (b : B) =>
    if h : b ∈ R then x (e ⟨b,h⟩) else f 1 b
  have inj : Function.Injective mask := by
    intro x y eq
    funext i
    obtain ⟨⟨b,hb⟩,rfl⟩ := e.surjective i
    simpa only [mask,dite_eq_left hb] using congrFun eq b
  choose F hF using fun x => onto (mask x)
  refine ⟨Fintype.card ↥R,?_,fun x => (F x).val,fun x => ⟨(F x).prop,?_⟩,?_⟩
  · have le := Finset.card_biUnion_le_card_mul U tags 1 (fun t _ => few t)
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_compl]
    omega
  · intro t ht
    apply same t (F x) 1
    intro b hb
    have no : b ∉ R := fun k => Finset.mem_compl.mp k (Finset.mem_biUnion.mpr ⟨t,ht,hb⟩)
    rw [hF]
    exact dite_eq_right no
  intro x y
  rw [← mod,hF,hF,inj.eq_iff]

theorem cube_lower (V : Ω → Submodule D (Fin n → D)) (real : Perm Ω → Prop)
    {π : G →* Perm Ω} (act : ∀ p, (∃ g, π g = p) ↔ real p)
    {m : ℕ} (h : Remaining V real m) (U : Finset (Ω × Ω × Ω))
    (detect : ∀ p, Pairs V p → (∀ t ∈ U, measure V p t = measure V 1 t) → real p) :
    m ≤ U.card := by
  obtain ⟨r,le,F,hF,diff⟩ := h U
  have same (x y : Fin r → Bool) : x = y := by
    obtain ⟨g,hg⟩ := (act _).mpr (detect (F x) (hF x).1 (hF x).2)
    obtain ⟨k,hk⟩ := (act _).mpr (detect (F y) (hF y).1 (hF y).2)
    exact (diff x y).mp ((act _).mp ⟨k * g⁻¹,by rw [map_mul,map_inv,hg,hk]⟩)
  by_contra ne
  exact Bool.false_ne_true (congrFun (same (fun _ => false) (fun _ => true)) ⟨0,by omega⟩)

def Sharp (V : Ω → Submodule D (Fin n → D)) (real : Perm Ω → Prop) (m : ℕ) : Prop :=
  Remaining V real m ∧
  (∃ S : Finset (Ω × Ω × Ω), S.card = m ∧ (∀ t ∈ S, EqualSides V t) ∧
    (∀ p, real p ↔ Pairs V p ∧ ∀ t ∈ S, measure V p t = measure V 1 t) ∧
    (∀ p q, Pairs V p → Pairs V q →
      ((∀ t ∈ S, measure V p t = measure V q t) ↔ real (q * p⁻¹)))) ∧
  (∀ U : Finset (Ω × Ω × Ω), (∀ p, Pairs V p →
      (∀ t ∈ U, measure V p t = measure V 1 t) → real p) → m ≤ U.card) ∧
  (∀ q : QueryTree (Ω × Ω × Ω) ℕ Bool,
    (∀ p, Pairs V p → (q.run (measure V p) = true ↔ real p)) →
    m ≤ (q.path (measure V 1)).length)

theorem sharp {xs : List (ℕ × ℕ)} (V : Ω → Submodule D (Fin n → D))
    {π : G →* Perm Ω} (tower : Tower π xs) (pairs : pairClosure π = pairRanks V)
    (real : Perm Ω → Prop) (act : ∀ p, (∃ g, π g = p) ↔ real p)
    (test : ∀ p, RankTest V p ↔ real p)
    (full : ∀ p, real p → AllIntersections V p) :
    Sharp V real (mirrorCount xs) := by
  have inv (g : G) (t) : query V (π g) t = query V 1 t := by
    obtain ⟨x,y,z⟩ := t
    have same := full _ ((act _).mp ⟨g,rfl⟩) {x,y,z}
    rw [iInf_insert (f := fun x => V (π g x)),iInf_insert (f := V),
      iInf_pair (f := fun x => V (π g x)),iInf_pair (f := V),← inf_assoc,← inf_assoc] at same
    exact same
  obtain ⟨B,hB,b,f,u⟩ := tower.table V pairs (fun p => (act p).trans (test p).symm) inv
  have mod (p q : pairRanks V) : f p = f q ↔ real (q.val * p.val⁻¹) := by
    rw [u.fibers,← act]
    exact exists_congr fun g => by
      rw [eq_mul_inv_iff_mul_eq,Perm.ext_iff]
      rfl
  have ref (p : pairRanks V) : f p = f 1 ↔ real p := by
    rw [eq_comm,mod]
    simp
  obtain ⟨S,card,good,eq⟩ := optimal_tests u.onto u.one u.detects
  have rem : Remaining V real (mirrorCount xs) := b ▸ remaining V real u.onto u.one mod
  refine ⟨rem,⟨S,card.trans b,good,?_,?_⟩,?_,?_⟩
  · intro p
    constructor
    · intro z
      have hp := ((test p).mpr z).1
      exact ⟨hp,(eq ⟨p,hp⟩ 1).mpr ((ref ⟨p,hp⟩).mpr z)⟩
    rintro ⟨hp,h⟩
    exact (ref ⟨p,hp⟩).mp ((eq ⟨p,hp⟩ 1).mp h)
  · intro p q hp hq
    exact (eq ⟨p,hp⟩ ⟨q,hq⟩).trans (mod _ _)
  · exact cube_lower V real act rem
  intro q ok
  have identity : real 1 := (act _).mp ⟨1,map_one _⟩
  classical
  apply le_trans _ (List.toFinset_card_le _)
  apply cube_lower V real act rem
  intro p hp answers
  apply (ok p hp).mp
  have agree := q.consistent (measure V p) (measure V 1)
    (fun t ht => answers t (List.mem_toFinset.mpr ht))
  exact agree.trans ((ok 1 (fun _ _ => rfl)).mpr identity)

end ExplicitTestAudit

namespace ExplicitTestAudit

open Module Equiv ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge

variable {K ι Ω Ω' D : Type} [Field K] [Field D] {n k m : ℕ} {a : ι → Fin k → ℕ}

def ordered {Ω : Type} (k : ℕ) (d : Ω → Ω → ℤ) (x : Ω) : List ℕ :=
  ((List.range k).map fun t : ℕ =>
    Nat.card {y : Ω // d x y = (t : ℤ) + 1}).filter (fun c => 0 < c)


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


def row (k : ℕ) (V : Ω → Submodule D (Fin n → D)) (x : Ω) : List ℕ :=
  ordered k (fun p q => (k : ℤ) - finrank D ↥(V p ⊓ V q)) x

theorem row_relabel (V : Ω → Submodule D (Fin n → D)) (W : Ω' → Submodule D (Fin n → D))
    (e : Ω ≃ Ω') (h : ∀ x, W (e x) = V x) (x : Ω) : row k V x = row k W (e x) := by
  unfold row ordered
  apply congrArg (List.filter (fun c : ℕ => decide (0 < c)))
  apply List.map_congr_left
  intro t _
  apply Nat.card_congr
  refine e.subtypeEquiv (fun y => ?_)
  have same : finrank D ↥(W (e x) ⊓ W (e y)) = finrank D ↥(V x ⊓ V y) :=
    congrArg (fun M : Submodule D (Fin n → D) => finrank D M) (congrArg₂ (· ⊓ ·) (h x) (h y))
  dsimp only
  exact iff_of_eq (congrArg (fun z => (k : ℤ) - (z : ℕ) = t + 1) same.symm)

theorem row_plane [CharZero K] [Fintype ι] (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m)) :
    row k flagPlane P = flagCounts s P := by
  have := (geometric_cell_finite K s).1
  refine order_distribution (fun H Q : ↥(solutions (geometricCell K ι n) a m) =>
    (k : ℤ) - (profile H Q).1) ?_ ?_ P
  · intro X Y
    rw [sub_eq_zero,eq_comm,Int.ofNat_inj,first_eq_iff]
  intro X Y ne
  have le : (profile X Y).1 ≤ k := (Submodule.finrank_mono inf_le_left).trans_eq X.prop.1
  have lt := mt (first_eq_iff X Y).mp ne
  omega
end ExplicitTestAudit



namespace ExplicitTestAudit
open Module Equiv ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ExplicitLabelAudit AlgebraicGeometry CategoryTheory

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
  {n k m : ℕ}

theorem both (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k*m)
    (pos : 0 < Nat.card (Planes K m a (col K ι n))) :
    let A := Planes K m a (col K ι n)
    let V : A → Submodule (E K ι n) (Fin n → E K ι n) := Subtype.val
    let W : Lifts K n m a → Submodule (E K ι n) (Fin n → E K ι n) := atLift
    ∃ xs : List (ℕ × ℕ), (∀ P, decodeCounts (row k V P) = some xs) ∧
      (∀ P, decodeCounts (row k W P) = some xs) ∧
      Sharp V (fun p => ∃ σ : GroupOf K ι n, ∀ X v,
        v ∈ V X ↔ (fun j => σ (v j)) ∈ V (p X)) (mirrorCount xs) ∧
      Sharp W (fun p => ∃ σ : GroupOf K ι n, ∀ X,
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.val = (p X).val) (mirrorCount xs) := by
  have z := ExplicitLabelAudit.raw (K := K) a hn rows bound area
  rw [col_eq] at pos z ⊢
  obtain ⟨_,⟨e,cover⟩,flags,lifts⟩ := z
  let s : Shape a n m := ⟨hn,rows,bound,area⟩
  obtain ⟨xs,g,i,h⟩ := tower_of_shape K s pos
  have decode (P : ↥(solutions (geometricCell K ι n) a m)) : decodeCounts (row k flagPlane P) =
      some xs := by rw [row_plane s,h,g.decodeCounts]
  refine ⟨xs,decode,fun P => ?_,?_,?_⟩
  · exact (congrArg decodeCounts (row_relabel (k := k) atLift flagPlane e cover P)).trans
      (decode (e P))
  · apply sharp _ g (flag_pair_closure s K)
    · intro p
      exact exists_congr fun σ => ⟨fun hp X => (move_iff σ X _).mp (DFunLike.congr_fun hp X),
        fun hp => Perm.ext fun X => (move_iff σ X _).mpr (hp X)⟩
    · exact fun p => (flags p).1
    exact fun p h => (flags p).2.mp ((flags p).1.mpr h)
  apply sharp _ i (incidence_pair_closure s K)
  · exact fun p => exists_congr fun σ => scheme_iff σ p
  · exact fun p => (lifts p).1
  exact fun p h => (lifts p).2.mp ((lifts p).1.mpr h)

#check remaining
#check cube_lower
#check sharp
#check both
#print axioms remaining
#print axioms cube_lower
#print axioms both
#print axioms sharp
#print axioms Tower.table
end ExplicitTestAudit

/- Independent arithmetic audit. The two actions are tested on the same
labels by a single automorphism fixing all algebraic constants. -/
namespace ExplicitArithmeticAudit

noncomputable section

open Module AlgebraicGeometry CategoryTheory
open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K L ι Ω : Type} [Field K] [Field L] {k n m : ℕ} {a : ι → Fin k → ℕ}

abbrev E (K ι : Type) [Field K] (n : ℕ) := AlgebraicClosure (CellField K ι n)
abbrev Gal (K ι : Type) [Field K] (n : ℕ) :=
  E K ι n ≃ₐ[CellField K ι n] E K ι n

theorem field (K ι : Type) [Field K] (n : ℕ) :
    CellField K ι n =
      FractionRing (MvPolynomial {t : ι × Fin n × Fin n // t.2.1 < t.2.2} K) := rfl

def column (K ι : Type) [Field K] (n : ℕ) (i : ι) (j r : Fin n) : E K ι n :=
  if h : j < r then algebraMap (CellRing K ι n) (E K ι n) (MvPolynomial.X ⟨(i,j,r),h⟩)
  else if j = r then 1 else 0

abbrev Planes (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  {P : Submodule (E K ι n) (Fin n → E K ι n) //
    finrank (E K ι n) P = k ∧ ∀ i j, j.val + 1 ≤ finrank (E K ι n)
      ↥(P ⊓ Submodule.span (E K ι n)
        (column K ι n i '' {l : Fin n | l.val < m + (j.val+1) - a i j}))}

abbrev Lifts (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :=
  GeoPoints (schubertMap K n m a) (AlgebraicClosure (CellField K ι n))

def read (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    Planes K n m a ≃ ↥(solutions (geometricCell K ι n) a m) := by
  have eq : column K ι n = fun i => ⇑(geometricCell K ι n i) := by
    funext i j r
    rw [geometricCell,cellFrame,basisOfColumns_coe,lower,column]
    by_cases h : j < r
    · rw [dite_eq_left h,ite_eq_left h,cellOver_strict _ _ ⟨(i,j,r),h⟩,
        IsScalarTower.algebraMap_apply (CellRing K ι n) (CellField K ι n)]
      rfl
    rw [dite_eq_right h,ite_eq_right h]
  exact Equiv.subtypeEquivRight fun P => by rw [eq]; rfl

def lift (K : Type) [Field K] (a : ι → Fin k → ℕ) (hn : n = k + m) :
    Lifts K n m a ≃ Planes K n m a :=
  (fieldLifts (generic_rows K n m a) hn).trans (read K n m a).symm

theorem read_val (x : Planes K n m a) : (read K n m a x).val = x.val := rfl

theorem actual (hn : n = k + m) (z : Lifts K n m a) :
    (lift K a hn z).val = underlying (universalRows K n a m) m z.val := by
  rw [← read_val,lift,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact fieldLifts_apply (generic_rows K n m a) hn z

theorem moves (σ : Gal K ι n) (P Q : Planes K n m a) :
    (∀ v, v ∈ P.val ↔ (fun i => σ (v i)) ∈ Q.val) ↔
      geometricAction K n m a σ (read K n m a P) = read K n m a Q := by
  rw [Subtype.ext_iff]
  change _ ↔ conjugatePlane σ P.val = Q.val
  constructor
  · intro h
    ext v
    rw [mem_conjugatePlane,h]
    simp
  intro h v
  rw [← h,mem_conjugatePlane]
  simp

/-- A single automorphism acts on every plane and every lift. -/
def paired (hn : n = k + m) (e : Planes K n m a ≃ Ω) (p : Equiv.Perm Ω) : Prop :=
  ∃ τ : Gal K ι n,
    (∀ x : E K ι n, IsAlgebraic K x → τ x = x) ∧
    (∀ (P : Planes K n m a) v, v ∈ P.val ↔ (fun i => τ (v i)) ∈ (e.symm (p (e P))).val) ∧
    ∀ z : Lifts K n m a, Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ z.val =
      ((lift K a hn).symm (e.symm (p (e (lift K a hn z))))).val

variable [Fintype ι] [CharZero K] [CharZero L]

theorem paired_iff (s : Shape a n m) (e : Planes K n m a ≃ Ω) (p : Equiv.Perm Ω) :
    paired s.size e p ↔ ∃ σ, geometricAction K n m a σ =
      (e.symm.trans (read K n m a)).permCongr p := by
  constructor
  · rintro ⟨τ,_,h,_⟩
    refine ⟨τ,Equiv.Perm.ext fun P => ?_⟩
    obtain ⟨Q,rfl⟩ := (read K n m a).surjective P
    simpa using (moves τ Q _).mp (h Q)
  rintro ⟨σ,hσ⟩
  obtain ⟨τ,fix,h,_⟩ := arithmetic_fixed_constants s σ
  have eq := h.trans hσ
  refine ⟨τ,fix,fun P => (moves τ _ _).mpr ?_,fun z => ?_⟩
  · simp [eq]
  change (incidenceAction K n m a τ z).val = _
  apply congrArg Subtype.val
  apply (fieldLifts (generic_rows K n m a) s.size).injective
  rw [incidence_equivariant,eq]
  simp [lift]

/-- The same test using the lifts alone, with any arithmetic automorphism. -/
theorem paired_lifts (s : Shape a n m) (e : Planes K n m a ≃ Ω) (p : Equiv.Perm Ω) :
    paired s.size e p ↔ ∃ σ : Gal K ι n,
      ∀ z : Lifts K n m a, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.val =
        ((lift K a s.size).symm (e.symm (p (e (lift K a s.size z))))).val := by
  constructor
  · rintro ⟨τ,_,_,h⟩
    exact ⟨τ,h⟩
  rintro ⟨σ,h⟩
  apply (paired_iff s e p).mpr
  refine ⟨σ,Equiv.Perm.ext fun P => ?_⟩
  obtain ⟨z,rfl⟩ := (fieldLifts (generic_rows K n m a) s.size).surjective P
  have hz : incidenceAction K n m a σ z =
      (lift K a s.size).symm (e.symm (p (e (lift K a s.size z)))) := Subtype.ext (h z)
  rw [← incidence_equivariant,hz]
  simp [lift]

/-- Keeping the very same labels and the same ambient field, any arithmetic
action can also be attained over the algebraic constants. -/
theorem fixed (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k*m) (σ : Gal K ι n) :
    ∃ τ : Gal K ι n, (∀ x : E K ι n, IsAlgebraic K x → τ x = x) ∧
      (∀ P Q : Planes K n m a, (∀ v, v ∈ P.val ↔ (fun i => σ (v i)) ∈ Q.val) ↔
        ∀ v, v ∈ P.val ↔ (fun i => τ (v i)) ∈ Q.val) ∧
      ∀ z : Lifts K n m a, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.val =
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ z.val := by
  obtain ⟨τ,fix,g,u⟩ := arithmetic_fixed_constants (a := a) ⟨hn,rows,bound,area⟩ σ
  exact ⟨τ,fix,fun P Q => by rw [moves σ P Q,moves τ P Q,g],
    fun z => congrArg Subtype.val (DFunLike.congr_fun u.symm z)⟩

/-- Test a specified permutation on these very labels. Only dimensions
of pair intersections and of equilateral triple intersections are used. -/
theorem ranks (s : Shape a n m) (e : Planes K n m a ≃ Ω) (p : Equiv.Perm Ω) :
    let d := fun x y => finrank (E K ι n) ↥((e.symm x).val ⊓ (e.symm y).val)
    let t := fun x y z => finrank (E K ι n) ↥((e.symm x).val ⊓ (e.symm y).val ⊓ (e.symm z).val)
    paired s.size e p ↔ (∀ x y, d (p x) (p y) = d x y) ∧
      (∀ x y z, d x y = d x z → d x y = d y z → t (p x) (p y) (p z) = t x y z) := by
  intro d t
  rw [paired_iff s,(arithmetic_flag_rank_table s _).1]
  have eq : SameRanks (fun x => (e.symm x).val) Subtype.val
      (e.symm.trans (read K n m a)) := SameRanks.of_eq fun _ => rfl
  exact eq.test p

/-- One comparison, for all ranks and all permutations, between the
same shapes over possibly unrelated characteristic-zero fields. -/
theorem comparison (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k*m) :
    ∃ (d : Planes K n m a ≃ Planes L n m a) (f : Lifts K n m a ≃ Lifts L n m a),
      (∀ z, d (lift K a hn z) = lift L a hn (f z)) ∧
      (∀ S : Set (Planes K n m a), finrank (E L ι n) ↥(⨅ x ∈ S, (d x).val) =
        finrank (E K ι n) ↥(⨅ x ∈ S, x.val)) ∧
      ∀ p, paired hn (Equiv.refl (Planes K n m a)) p ↔
        paired hn (Equiv.refl (Planes L n m a)) (d.permCongr p) := by
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  obtain ⟨e,_,h⟩ := flag_constants K L s
  let d := (read K n m a).trans (e.trans (read L n m a).symm)
  have left : SameRanks Subtype.val Subtype.val (read K n m a) := SameRanks.of_eq fun _ => rfl
  have right : SameRanks Subtype.val Subtype.val (read L n m a) := SameRanks.of_eq fun _ => rfl
  have r : SameRanks Subtype.val Subtype.val d := left.trans (h.trans right.symm)
  refine ⟨d,(lift K a hn).trans (d.trans (lift L a hn).symm),fun z => by simp,r,fun p => ?_⟩
  have k := ranks s (Equiv.refl (Planes K n m a)) p
  have l := ranks s (Equiv.refl (Planes L n m a)) (d.permCongr p)
  exact k.trans ((r.test p).symm.trans l.symm)

/-- The forward statement on the displayed planes and actual lifts.
The image checks include arbitrary tuples of independent local moves
through Full. A single choice of automorphism suffices for both actions. -/
theorem forward (K : Type) [Field K] [CharZero K]
    (a : ι → Fin k → ℕ) (hn : n = k + m) (rows : ∀ i, Antitone (a i))
    (bound : ∀ i j, a i j ≤ m) (area : ∑ i, ∑ j, a i j = k*m)
    (hd : 0 < Nat.card (Planes K n m a)) :
    let π := (read K n m a).symm.permCongrHom.toMonoidHom.comp (geometricAction K n m a)
    Full π ∧ Full (incidenceAction K n m a) ∧
      ∀ p, (∃ g, π g = p) ↔ paired hn (Equiv.refl (Planes K n m a)) p := by
  intro π
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  have ok := arithmetic_full s (hd.trans_eq (Nat.card_congr (read K n m a)))
  have same : SameAction π (geometricAction K n m a) (read K n m a) :=
    SameAction.of_equivariant (fun _ _ => (read K n m a).apply_symm_apply _)
  exact ⟨ok.1.transfer same.symm,ok.2,fun p =>
    (image_congr_iff same p).trans (paired_iff s (Equiv.refl (Planes K n m a)) p).symm⟩

/-- One proper shape of positive degree realizes the entire image
uniformly over all fields of characteristic zero. -/
theorem classification {G Ω : Type} [Group G] (π : G →* Equiv.Perm Ω) :
    Full π ↔
      ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ) (hn : n = k + m),
        0 < k ∧ 0 < m ∧ (∀ i, ∃ j, 0 < a i j) ∧
        (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j = k*m) ∧
        ∀ (K : Type) [Field K] [CharZero K],
          0 < Nat.card (Planes K n m a) ∧
          ∃ e : Planes K n m a ≃ Ω, ∀ p, (∃ g, π g = p) ↔ paired hn e p := by
  constructor
  · intro h
    obtain ⟨ι,t,n,m,k,a,s,hk,hm,pos,all⟩ := (arithmetic_classification π).mp h
    obtain ⟨hn,rows,bound,area⟩ := s
    refine ⟨ι,t,n,m,k,a,hn,hk,hm,pos,rows,bound,area,fun K _ _ => ?_⟩
    obtain ⟨hd,⟨d,im⟩,_⟩ := all K
    let r := read K n m a
    refine ⟨hd.trans_eq (Nat.card_congr r).symm,r.trans d,fun p => ?_⟩
    have eq : (r.trans d).symm.trans r = d.symm := by ext; simp
    rw [paired_iff (a := a) ⟨hn,rows,bound,area⟩,image_congr_iff im.symm]
    exact iff_of_eq (congrArg (fun u => ∃ σ, geometricAction K n m a σ = Equiv.permCongr u p)
      eq.symm)
  rintro ⟨ι,t,n,m,k,a,hn,_,_,_,rows,bound,area,all⟩
  obtain ⟨hd,e,he⟩ := all ℚ
  have s : Shape a n m := ⟨hn,rows,bound,area⟩
  have same : SameAction π (geometricAction ℚ n m a) (e.symm.trans (read ℚ n m a)) :=
    SameAction.of_image_iff (fun p => (he p).trans (paired_iff s e p))
  exact (arithmetic_full s (hd.trans_eq (Nat.card_congr (read ℚ n m a)))).1.transfer same.symm

end
end ExplicitArithmeticAudit

namespace IndependentPrimary
open CategoryTheory ExplicitFlagAudit ThreePlane.Exchange ThreePlane.Exchange.Letters
open ThreePlane.Exchange.Realize Equiv

abbrev Parent := {s : Finset (Fin 2) // s.card = 1}
abbrev Child := {s : Finset (Fin 4) // s.card = 2}
abbrev Points := Parent × Child

theorem sizes : Fintype.card Parent = 2 ∧ Fintype.card Child = 6 ∧ Fintype.card Points = 12 := by
  simp only [Points,Fintype.card_prod,Parent,Child,Fintype.card_finset_len,Fintype.card_fin]
  decide

def Allowed (p : Perm Points) : Prop :=
  ∃ δ : Perm (Fin 2), ∃ σ : Parent → Perm (Fin 4), ∀ i a,
    p (i,a) = (subsetAction _ 1 δ i, subsetAction _ 2 (σ i) a)

theorem all_choices : Tower false Allowed := by
  have h := unpack (full_wreath (Realize.full_subset (Λ := Fin 2) (j := 1)
    (by decide) (by decide)) (Realize.full_subset (Λ := Fin 4) (j := 2)
      (by decide) (by decide)))
  apply Eq.mp _ h
  congr 1
  ext p
  exact ⟨fun ⟨g,hg⟩ => hg ▸ g.prop,fun hp => ⟨⟨p,hp⟩,rfl⟩⟩

theorem allowed_card : Nat.card {p // Allowed p} = 1152 := by
  let q := subsetAction (Fin 2) 1
  let α := subsetAction (Fin 4) 2
  let Y := Perm (Fin 2) × (Parent → Perm (Fin 4))
  let f : Y → {p // Allowed p} :=
    fun w => ⟨coordinatePerm q α w.1 w.2, w.1, w.2, fun i a => rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      have left := subsetAction_injective (Λ := Fin 2) (r := 1) (by decide) (by decide)
      have right := subsetAction_injective (Λ := Fin 4) (r := 2) (by decide) (by decide)
      have point (i : Parent) (a : Child) :
          (q x.1 i, α (x.2 i) a) = (q y.1 i, α (y.2 i) a) :=
        congrArg (fun z => z.val (i,a)) eq
      exact Prod.ext (left (Equiv.ext fun i =>
        congrArg Prod.fst (point i ⟨{0,1}, by decide⟩))) (funext fun i =>
          right (Equiv.ext fun a => congrArg Prod.snd (point i a)))
    rintro ⟨p,δ,σ,h⟩
    exact ⟨(δ,σ),Subtype.ext (Equiv.ext fun x => (h x.1 x.2).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  dsimp only [Y]
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Parent),
    Nat.card_eq_fintype_card (α := Perm (Fin 2)),Nat.card_eq_fintype_card (α := Perm (Fin 4)),
    Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,sizes.1]
  decide

theorem realized :
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      0 < Fintype.card ι ∧ n = k+m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j = k * m) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
        Nat.card (PL m a (columns K ι n)) = 12 ∧
        ∃ e : PL m a (columns K ι n) ≃ Points,
          ∀ p, Allowed p ↔ ∃ σ : Gal K ι n, ∀ X, actsP σ X (e.symm (p (e X))) := by
  obtain ⟨ι,t,n,m,k,a,hn,hk,hm,ht,hr,hb,ha,all⟩ := (exact_list _).mp all_choices
  refine ⟨ι,t,n,m,k,a,?_,hn,hk,hm,ht,hr,hb,ha,fun K _ _ _ => ?_⟩
  · by_contra! no
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at ha
    omega
  obtain ⟨_,e,h⟩ := all K
  exact ⟨(Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans sizes.2.2),e,h⟩

theorem excludes_empty {A : Perm Empty → Prop} : ¬ Tower false A := by
  intro h
  obtain ⟨_,p,_⟩ := pack h
  obtain ⟨x⟩ := p.nonempty
  exact x.elim

theorem all_incidence {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {n m k : ℕ} {a : ι → Fin k → ℕ}
    (hn : n = k+m) (hr : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m)
    (ha : ∑ i, ∑ j, a i j = k*m)
    {Ω : Type} (A : Perm Ω → Prop) (e : PL m a (columns K ι n) ≃ Ω)
    (occ : ∀ p, A p ↔ ∃ σ, ∀ X, actsP σ X (e.symm (p (e X))))
    {Z : AlgebraicGeometry.Scheme.{0}}
    (i : Z ⟶ BaseProduct K ι n m) (hi : IsIncidence a i) :
    ∃ f : Lift i ≃ Ω, ∀ p, A p ↔ ∃ σ, ∀ X, actsL σ X (f.symm (p (f X))) := by
  obtain ⟨_,_,⟨d,_,match_acts⟩,_⟩ := all_presentations K a hn hr hb ha i hi
  refine ⟨d.trans e,fun p => ?_⟩
  rw [occ]
  apply exists_congr
  intro σ
  constructor
  · exact fun h X => (match_acts σ X _).mpr (by simpa using h (d X))
  intro h X
  obtain ⟨x,rfl⟩ := d.surjective X
  simpa using (match_acts σ x _).mp (h x)

open ThreePlane.Frame ThreePlane.Bridge
theorem empty_flags (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    let a : Empty → Fin 0 → ℕ := fun _ _ => 0
    Shape a 0 0 ∧ 0 < ThreePlane.Duality.genericDegree K 0 0 a ∧
      Wreath.Full (geometricAction K 0 0 a) ∧ Wreath.Full (incidenceAction K 0 0 a) := by
  intro a
  have s : Shape a 0 0 := ⟨rfl,fun i => i.elim,fun i => i.elim,by simp⟩
  have p : 0 < ThreePlane.Duality.genericDegree K 0 0 a := by
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨⊥, by simp, fun i => i.elim⟩⟩,(geometric_cell_finite K s).1⟩
  exact ⟨s,p,ThreePlane.Place.schubert_full s p⟩

abbrev eight : Fin 4 ⊕ Fin 4 → Fin 6 → ℕ :=
  Realize.parts (Four.parts 4 2) 4 2 1

theorem specific (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Shape eight 12 6 ∧ (∀ i, ∃ r, 0 < eight i r) ∧
    Nat.card (PL 6 eight (columns K (Fin 4 ⊕ Fin 4) 12)) = 12 ∧
    ∃ e : PL 6 eight (columns K (Fin 4 ⊕ Fin 4) 12) ≃ Points,
      ∀ p, Allowed p ↔ ∃ σ, ∀ X, actsP σ X (e.symm (p (e X))) := by
  obtain ⟨s,_,h⟩ := Four.realize K (by decide : 2 ≤ 4)
  have f := (Realize.full_subset (Λ := Fin 4) (j := 2) (by decide) (by decide)).transfer h.symm
  obtain ⟨_,w⟩ := four_extension K s f (by decide : 1 ≤ 1) (by decide : 2*1 ≤ 2)
  have m := w.same.trans (wreath_right _ h)
  rw [columns_eq]
  let W := wreath (subsetAction (Fin 2) 1) (subsetAction (Fin 4) 2)
  have model : ∃ e, SameAction (geometricAction K 12 6 eight) W e := ⟨_,m⟩
  obtain ⟨e,z⟩ := model
  refine ⟨Realize.shape s (by decide : 1 ≤ 2),by decide,
    (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans sizes.2.2),e,fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨σ,match_acts⟩ := z.backward ⟨p,hp⟩
    exact ⟨σ,fun X => (vector_move K 12 6 eight σ X _).mpr (e.eq_symm_apply.mpr (match_acts X))⟩
  rintro ⟨σ,hσ⟩
  obtain ⟨g,hg⟩ := z.forward σ
  have rp : p = g.val := by
    apply Equiv.ext
    intro x
    obtain ⟨X,rfl⟩ := e.surjective x
    exact (e.eq_symm_apply.mp ((vector_move K 12 6 eight σ X _).mp (hσ X))).symm.trans (hg X)
  exact rp.symm ▸ g.prop

theorem specific_both (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    let I := Fin 4 ⊕ Fin 4
    let P := PL 6 eight (columns K I 12)
    Tower false (fun p : Perm P => ∃ σ, ∀ X, actsP σ X (p X)) ∧
      ∃ (Z : AlgebraicGeometry.Scheme.{0}) (i : Z ⟶ BaseProduct K I 12 6), IsIncidence eight i ∧
        Tower false (fun p : Perm (Lift i) => ∃ σ, ∀ X, actsL σ X (p X)) ∧
        ∃ e : Lift i ≃ Points, ∀ p, Allowed p ↔ ∃ σ, ∀ X, actsL σ X (e.symm (p (e X))) := by
  obtain ⟨s,_,d,e,h⟩ := specific K
  obtain ⟨a,Z,i,hi,b,_⟩ := unrestricted K eight s.size s.rows s.bound s.area (by rw [d]; decide)
  exact ⟨a,Z,i,hi,b,all_incidence s.size s.rows s.bound s.area Allowed e h i hi⟩

#print axioms specific_both
#print axioms specific
#print axioms all_incidence
#print axioms empty_flags
#print axioms allowed_card
#print axioms realized
#print axioms excludes_empty

end IndependentPrimary

namespace ExplicitUnorderedAudit

open Module ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Profile ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ThreePlane.Exchange.Letters ExplicitDistanceAudit

/-- A raw permutation predicate matching a given list, inner level first.
Each permutation of the base can be paired with *every* tuple of letters,
one independent permutation for each source fiber. -/
inductive Independent : {Ω : Type} → (Equiv.Perm Ω → Prop) → List (ℕ × ℕ) → Prop
  | point {Ω : Type} {A : Equiv.Perm Ω → Prop}
      (one : ∃ x : Ω, ∀ y, y = x) (all : ∀ p, A p) : Independent A []
  | step {Ω I Λ : Type} [Fintype I] [Fintype Λ] {j : ℕ}
      {A : Equiv.Perm Ω → Prop} {Q : Equiv.Perm I → Prop} {xs : List (ℕ × ℕ)}
      (e : Ω ≃ I × {s : Finset Λ // s.card = j})
      (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (old : Independent Q xs)
      (exactly : ∀ p, A p ↔ ∃ δ, Q δ ∧ ∃ σ : I → Equiv.Perm Λ, ∀ x,
        (e (p x)).1 = δ (e x).1 ∧
        ∀ u, u ∈ (e x).2.val ↔ σ (e x).1 u ∈ (e (p x)).2.val) :
      Independent A ((Fintype.card Λ,j) :: xs)

variable {Ω G : Type} [Group G] {π : G →* Equiv.Perm Ω} {xs : List (ℕ × ℕ)}

theorem unroll (t : Tower π xs) :
    Independent (fun p => ∃ g, π g = p) xs := by
  induction t with
  | @point G Ω _ π one =>
    refine .point one (fun p => ⟨1,?_⟩)
    obtain ⟨x,hx⟩ := one
    exact Equiv.ext fun y => (hx _).trans (hx _).symm
  | @layer G Ω Q I Λ _ _ _ _ π q j e xs old lo hi stage ih =>
    refine .step e lo hi ih (fun p => ?_)
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨δ,σ,_,h⟩ := stage.forward g
      refine ⟨q δ,⟨δ,rfl⟩,σ,fun x => ?_⟩
      obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
      erw [e.apply_symm_apply,h i y]
      exact ⟨rfl,fun u => by simp only [subsetAction_apply,mem_subsetPerm,
        Equiv.symm_apply_apply]⟩
    rintro ⟨_,⟨δ,rfl⟩,σ,h⟩
    obtain ⟨g,hg⟩ := stage.backward δ σ (constant_bot _)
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

open ThreePlane.Exchange.Realize in
theorem rebuild {A : Equiv.Perm Ω → Prop} (t : Independent A xs) :
    ∃ P : Subgroup (Equiv.Perm Ω), Tower P.subtype xs ∧ ∀ p, p ∈ P ↔ A p := by
  induction t with
  | point one all => exact ⟨⊤,.point one,fun p => iff_of_true (Subgroup.mem_top _) (all p)⟩
  | @step Ω I Λ _ _ j A Q xs e lo hi _ image ih =>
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
        rw [eq]
        exact w.property
      refine ⟨⟨_,p⟩,fun i x => ?_⟩
      exact (Equiv.congr_fun eq (i,x)).trans (hw i x)
    refine ⟨P,prev.layer lo hi (wrap_iff.mp actual),fun p => ?_⟩
    rw [image]
    constructor
    · intro hp
      obtain ⟨δ,σ,h⟩ := actual.forward ⟨p,hp⟩
      refine ⟨δ.val,(old _).mp δ.property,σ,fun x => ?_⟩
      obtain ⟨⟨i,y⟩,rfl⟩ := e.symm.surjective x
      have a : e (p (e.symm (i,y))) = (δ.val i,subsetAction Λ j (σ i) y) := h i y
      rw [a,e.apply_symm_apply]
      exact ⟨rfl,fun u => by simp only [subsetAction_apply,mem_subsetPerm,Equiv.symm_apply_apply]⟩
    rintro ⟨δ,hδ,σ,h⟩
    refine ⟨⟨δ,(old _).mpr hδ⟩,σ,fun i y => ?_⟩
    specialize h (e.symm (i,y))
    rw [e.apply_symm_apply] at h
    change e (p (e.symm (i,y))) = (δ i,subsetAction Λ j (σ i) y)
    refine Prod.ext h.1 (Subtype.ext (Finset.ext fun u => ?_))
    have w := h.2 ((σ i).symm u)
    simp only [Equiv.apply_symm_apply] at w
    erw [subsetAction_apply,mem_subsetPerm]
    exact w.symm

theorem independent_iff :
    Independent (fun p => ∃ g, π g = p) xs ↔ Tower π xs := by
  refine ⟨fun h => ?_,unroll⟩
  obtain ⟨P,t,eq⟩ := rebuild h
  apply t.transfer (f := Equiv.refl Ω)
  constructor
  · intro p
    obtain ⟨g,hg⟩ := (eq p.val).mp p.property
    exact ⟨g,fun x => (Equiv.congr_fun hg x).symm⟩
  exact fun g => ⟨⟨π g,(eq _).mpr ⟨g,rfl⟩⟩,fun _ => rfl⟩

variable {K ι : Type} [Field K] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- One field automorphism must act by the specified permutation on every plane. -/
def actual (p : Equiv.Perm (Raw K n m a)) : Prop :=
  ∃ σ : Gal K ι n, ∀ P x, x ∈ P.val ↔ (fun i => σ (x i)) ∈ (p P).val

theorem actual_eq (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    (actual : Equiv.Perm (Raw K n m a) → Prop) = (fun p => ∃ g, act K n m a g = p) := by
  funext p
  apply propext
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ,Equiv.Perm.ext fun P => (act_iff _ _ _).mpr (h P)⟩
  rintro ⟨g,rfl⟩
  exact ⟨g,fun P => (act_iff _ _ _).mp rfl⟩

theorem actual_iff :
    Independent (actual : Equiv.Perm (Raw K n m a) → Prop) xs ↔
      Tower (act K n m a) xs := by
  rw [actual_eq,independent_iff]

theorem cardinal (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    Nat.card {p : Equiv.Perm (Raw K n m a) // actual p} = imageOrder (act K n m a) := by
  rw [actual_eq]
  rfl

theorem exact_twos {N v : ℕ} (h : 0 < N) :
    (2^v ∣ N ∧ ¬ 2^(v+1) ∣ N) ↔ N.factorization 2 = v := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization h.ne',
    Nat.prime_two.pow_dvd_iff_le_factorization h.ne']
  omega

/-- Every entry retains its multiplicity. The scale at level i is the
product of subset counts strictly before i. -/
def prefixProducts (xs : List (ℕ × ℕ)) : List ℕ :=
  (List.range xs.length).flatMap fun i =>
    let u := xs[i]?.getD (0,0)
    let D := ((xs.take i).map fun z => z.1.choose z.2).prod
    (List.range u.2).map fun t => D * (u.2.choose (t+1) * (u.1-u.2).choose (t+1))

/-- The exponent of each factorial is the product of subset counts
strictly after that level. -/
def suffixPowers (xs : List (ℕ × ℕ)) : ℕ :=
  ((List.range xs.length).map fun i =>
    (xs[i]?.getD (0,0)).1.factorial ^ (((xs.drop (i+1)).map fun z => z.1.choose z.2).prod)).prod

theorem prefix_eq (xs : List (ℕ × ℕ)) : prefixProducts xs = towerCounts xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨N,a⟩ := z
    rw [towerCounts,← ih]
    simp only [prefixProducts,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.flatMap_map,List.getElem?_cons_zero,Option.getD_some,List.take_zero,List.map_nil,
      List.prod_nil,one_mul,List.getElem?_cons_succ,List.take_succ_cons,List.map_cons,
      List.prod_cons,List.map_flatMap,List.map_map,Function.comp_def,mul_assoc,levelCounts]

theorem suffix_eq (xs : List (ℕ × ℕ)) : suffixPowers xs = towerOrder xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨N,a⟩ := z
    rw [towerOrder,← ih]
    simp only [suffixPowers,List.length_cons,List.range_succ_eq_map,List.map_cons,
      List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,List.drop_zero,
      List.prod_cons,List.map_map,Function.comp_def,List.getElem?_cons_succ,towerDegree]

theorem decode_formula (cs : List ℕ) (v : ℕ) (xs : List (ℕ × ℕ)) :
    decodeUnordered cs v = some xs ↔
      (∀ z ∈ xs, 1 ≤ z.2 ∧ 2*z.2 ≤ z.1) ∧
      cs.Perm ((List.range xs.length).flatMap fun i =>
        let u := xs[i]?.getD (0,0)
        let D := ((xs.take i).map fun z => z.1.choose z.2).prod
        (List.range u.2).map fun t => D * (u.2.choose (t+1) * (u.1-u.2).choose (t+1))) ∧
      (let M := ((List.range xs.length).map fun i =>
        (xs[i]?.getD (0,0)).1.factorial ^ (((xs.drop (i+1)).map fun z => z.1.choose z.2).prod)).prod
       2^v ∣ M ∧ ¬ 2^(v+1) ∣ M) := by
  change _ ↔ _ ∧ cs.Perm (prefixProducts xs) ∧ 2^v ∣ suffixPowers xs ∧ ¬ 2^(v+1) ∣ suffixPowers xs
  rw [decodeUnordered_eq_some_iff,prefix_eq,suffix_eq,exact_twos (towerOrder_pos _)]

theorem actual_pair (X Y U V : Raw K n m a) :
    (∃ p, actual p ∧ p X = U ∧ p Y = V) ↔ PairOrbit (act K n m a) X Y U V := by
  rw [actual_eq]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,h,t⟩
    exact ⟨g,h,t⟩
  rintro ⟨g,h,t⟩
  exact ⟨_,⟨g,rfl⟩,h,t⟩

theorem same_twos {M N : ℕ} (hm : 0 < M) (hn : 0 < N) :
    (∀ t : ℕ, 2^t ∣ M ↔ 2^t ∣ N) ↔ M.factorization 2 = N.factorization 2 := by
  simp only [Nat.prime_two.pow_dvd_iff_le_factorization hm.ne',
    Nat.prime_two.pow_dvd_iff_le_factorization hn.ne']
  exact ⟨fun h => le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl),fun e _ => by rw [e]⟩

theorem valuation_count {G Ω : Type} [Group G] {π : G →* Equiv.Perm Ω}
    {xs : List (ℕ × ℕ)} (h : Tower π xs) (cs : List ℕ) (input : cs.Perm (towerCounts xs)) :
    Nat.card {v : ℕ // ∃ ys, decodeUnordered cs v = some ys} =
      2 ^ ambiguityCount ((Unordered.decode cs).getD []) := by
  let C := {ys // (∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
    (↑(towerCounts ys) : Multiset ℕ) = ↑(towerCounts xs)}
  let V := {v : ℕ // ∃ ys, decodeUnordered cs v = some ys}
  have app (y : C) : decodeUnordered cs ((towerOrder y.val).factorization 2) = some y.val :=
    decodeUnordered_eq_some_iff.mpr ⟨y.prop.1,
      input.trans (Multiset.coe_eq_coe.mp y.prop.2.symm),rfl⟩
  let f : C → V := fun y => ⟨_,y.val,app y⟩
  have bij : Function.Bijective f := by
    constructor
    · intro y z hy
      have eq : (towerOrder y.val).factorization 2 = (towerOrder z.val).factorization 2 :=
        congrArg Subtype.val hy
      exact Subtype.ext (Option.some.inj ((app y).symm.trans (by rw [eq,app])))
    rintro ⟨v,ys,e⟩
    obtain ⟨ok,perm,g⟩ := decodeUnordered_eq_some_iff.mp e
    exact ⟨⟨ys,ok,Multiset.coe_eq_coe.mpr (perm.symm.trans input)⟩,Subtype.ext g⟩
  rw [Unordered.decode_expanded h.parameters (Multiset.coe_eq_coe.mpr input)]
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans h.unordered_count

variable [CharZero K] [Fintype ι]

theorem row (s : Shape a n m) (P : Raw K n m a) :
    counts P = flagCounts s (read K n m a P) := by
  have := (geometric_cell_finite K s).1
  let d := fun V W : ↥(solutions (geometricCell K ι n) a m) => (k : ℤ) - (profile V W).1
  refine (bins d (read K n m a) (fun _ _ => rfl) P).trans
    (order_distribution d ?_ ?_ (read K n m a P))
  · intro X Y
    obtain ⟨U,rfl⟩ := (read K n m a).surjective X
    obtain ⟨V,rfl⟩ := (read K n m a).surjective Y
    change (k : ℤ) - finrank (E K ι n) ↥(U.val ⊓ V.val) = 0 ↔ _
    rw [(read K n m a).injective.eq_iff,← (intersection_bound U V).2]
    omega
  intro X Y h
  obtain ⟨U,rfl⟩ := (read K n m a).surjective X
  obtain ⟨V,rfl⟩ := (read K n m a).surjective Y
  have cap := (intersection_bound U V).1
  have ne := mt (intersection_bound U V).2.mp ((read K n m a).injective.ne_iff.mp h)
  change 0 < (k : ℤ) - finrank (E K ι n) ↥(U.val ⊓ V.val) ∧
    (k : ℤ) - finrank (E K ι n) ↥(U.val ⊓ V.val) ≤ k
  omega

theorem setup (s : Shape a n m) (P : Raw K n m a) :
    ∃ xs, Tower (act K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      ∀ Q : Raw K n m a, counts Q = towerCounts xs := by
  obtain ⟨xs,t,i,all⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨read K n m a P⟩,(geometric_cell_finite K s).1⟩)
  have h : SameAction (act K n m a) (geometricAction K n m a) (read K n m a) :=
    SameAction.of_equivariant (fun σ Q => act_read σ Q)
  exact ⟨xs,t.transfer h.symm,i,fun Q => (row s Q).trans (all _)⟩

/-- The number of different achievable valuations is exactly the
number of independent choices of how to resolve the six-point ambiguity. -/
theorem raw_valuations (s : Shape a n m) (P : Raw K n m a) (cs : List ℕ)
    (input : cs.Perm (counts P)) :
    Nat.card {v : ℕ // ∃ ys, decodeUnordered cs v = some ys} =
      2 ^ ambiguityCount ((Unordered.decode cs).getD []) := by
  obtain ⟨xs,t,_,all⟩ := setup s P
  exact valuation_count t cs (by rwa [← all P])

/-- Forgetting the labels of pair orbits and forgetting the order of
the multiset give equivalent *existence* tests up to relabeling.
A bijection in the first test need not work in the second. -/
theorem raw_compare {L κ : Type} [Field L] [CharZero L] [Fintype κ]
    {o l r : ℕ} {b : κ → Fin l → ℕ}
    (s : Shape a n m) (t : Shape b o r) (P : Raw K n m a) (Q : Raw L o r b) :
    ((counts P).Perm (counts Q) ↔
      ∃ f : Raw K n m a ≃ Raw L o r b, ∀ X Y U V,
        (∃ p, actual p ∧ p X = U ∧ p Y = V) ↔
        ∃ q, actual q ∧ q (f X) = f U ∧ q (f Y) = f V) ∧
    (((counts P).Perm (counts Q) ∧
      ∀ i : ℕ, 2^i ∣ Nat.card {p : Equiv.Perm (Raw K n m a) // actual p} ↔
        2^i ∣ Nat.card {q : Equiv.Perm (Raw L o r b) // actual q}) ↔
      ∃ f : Raw K n m a ≃ Raw L o r b, ∀ p, actual p ↔ actual (f.permCongr p)) := by
  obtain ⟨xs,x,_,hx⟩ := setup s P
  obtain ⟨ys,y,_,hy⟩ := setup t Q
  rw [hx,hy,cardinal,cardinal,same_twos (by rw [x.order]; exact towerOrder_pos _)
    (by rw [y.order]; exact towerOrder_pos _)]
  constructor
  · simp only [actual_pair]
    rw [← Multiset.coe_eq_coe]
    exact x.unordered_iff y
  rw [← x.unordered_twos y,actual_eq,actual_eq]
  exact ⟨fun ⟨_,h⟩ => ⟨_,image_congr_iff h⟩,
    fun ⟨_,h⟩ => ⟨_,SameAction.of_image_iff h⟩⟩

/-- The row can arrive in arbitrary order. Its multiplicities and the
valuation of the number of distinct permutations suffice, including for
the actual incidence action. No positive-degree premise is needed once
one solution has been supplied. -/
theorem decode_raw (a : ι → Fin k → ℕ) (hn : n = k+m)
    (rows : ∀ i, Antitone (a i)) (bound : ∀ i j, a i j ≤ m)
    (area : ∑ i, ∑ j, a i j = k*m) (P : Raw K n m a) (cs : List ℕ) (v : ℕ)
    (values : cs.Perm (counts P))
    (order : let N := Nat.card {p : Equiv.Perm (Raw K n m a) // actual p}
             2^v ∣ N ∧ ¬ 2^(v+1) ∣ N) :
    (∃ xs, decodeUnordered cs v = some xs) ∧
    ∀ xs, (decodeUnordered cs v = some xs ↔
      Independent (fun p : Equiv.Perm (Raw K n m a) =>
        ∃ σ : Gal K ι n, ∀ X x, x ∈ X.val ↔ (fun j => σ (x j)) ∈ (p X).val) xs) ∧
      (decodeUnordered cs v = some xs ↔
        Independent (fun p => ∃ σ, incidenceAction K n m a σ = p) xs) := by
  obtain ⟨ys,t,i,all⟩ := setup ⟨hn,rows,bound,area⟩ P
  rw [all P] at values
  dsimp only at order
  rw [cardinal,t.order,exact_twos (towerOrder_pos _)] at order
  have eq := t.decode_unordered values
  rw [t.order,order] at eq
  refine ⟨⟨ys,eq⟩,fun xs => ?_⟩
  change (_ ↔ Independent actual _) ∧ _
  rw [eq,Option.some.injEq,actual_iff,independent_iff]
  exact ⟨⟨fun h => h ▸ t,t.unique⟩,⟨fun h => h ▸ i,i.unique⟩⟩

/-- Validity of arbitrary inputs. One set of partitions works uniformly
over all characteristic-zero fields, with ordinary independent generic flags. -/
theorem decode_iff_uniform (cs : List ℕ) (v : ℕ) (xs : List (ℕ × ℕ)) :
    decodeUnordered cs v = some xs ↔
    ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ 0 < k ∧ 0 < m ∧ (∀ i, ∃ r, 0 < a i r) ∧
      (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧ (∑ i, ∑ j, a i j = k*m) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        Nonempty (Raw K n m a) ∧ (∀ P : Raw K n m a, cs.Perm (counts P)) ∧
        (let N := Nat.card {p : Equiv.Perm (Raw K n m a) // actual p}
         2^v ∣ N ∧ ¬ 2^(v+1) ∣ N) ∧
        Independent (fun p : Equiv.Perm (Raw K n m a) =>
          ∃ σ : Gal K ι n, ∀ X x, x ∈ X.val ↔ (fun j => σ (x j)) ∈ (p X).val) xs ∧
        Independent (fun p => ∃ σ, incidenceAction K n m a σ = p) xs := by
  constructor
  · intro h
    obtain ⟨ok,perm,val⟩ := decodeUnordered_eq_some_iff.mp h
    obtain ⟨_,_,_,π,t⟩ := tower_exists xs ok
    obtain ⟨ι,f,n,m,k,a,s,hk,hm,pos,w⟩ := (arithmetic_classification π).mp t.full
    refine ⟨ι,f,n,m,k,a,s.size,hk,hm,pos,s.rows,s.bound,s.area,fun K _ _ => ?_⟩
    obtain ⟨hd,⟨_,same⟩,_⟩ := w K
    obtain ⟨ys,u,i,all⟩ := arithmetic_of_shape s hd
    obtain rfl := u.unique_of_same t same
    obtain ⟨⟨P⟩,_⟩ := Nat.card_pos_iff.mp hd
    obtain ⟨Q,rfl⟩ := (read K n m a).surjective P
    have r : SameAction (act K n m a) (geometricAction K n m a) (read K n m a) :=
      SameAction.of_equivariant (fun σ W => act_read σ W)
    have b := u.transfer r.symm
    refine ⟨⟨Q⟩,fun T => by rw [row s,all]; exact perm,?_,actual_iff.mpr b,unroll i⟩
    dsimp only
    rw [cardinal,b.order,exact_twos (towerOrder_pos _)]
    exact val
  rintro ⟨ι,f,n,m,k,a,hn,_,_,_,rows,bound,area,w⟩
  obtain ⟨⟨P⟩,e,order,act',_⟩ := w ℚ
  exact (((decode_raw a hn rows bound area P cs v (e P) order).2 xs).1).mpr act'

/-- A rejected input is impossible even if only one characteristic-zero
field is considered and even if the shape is allowed to have empty rows. -/
theorem decode_none_iff_no_shape (K : Type) [Field K] [CharZero K] (cs : List ℕ) (v : ℕ) :
    decodeUnordered cs v = none ↔
    ¬ ∃ ι : Type, ∃ (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ),
      n = k + m ∧ (∀ i, Antitone (a i)) ∧ (∀ i j, a i j ≤ m) ∧
      (∑ i, ∑ j, a i j = k*m) ∧
      (∃ P : Raw K n m a, cs.Perm (counts P)) ∧
      let N := Nat.card {p : Equiv.Perm (Raw K n m a) // actual p}
      2^v ∣ N ∧ ¬ 2^(v+1) ∣ N := by
  constructor
  · rintro h ⟨ι,f,n,m,k,a,hn,rows,bound,area,⟨P,e⟩,order⟩
    obtain ⟨xs,g⟩ := (decode_raw a hn rows bound area P cs v e order).1
    rw [h] at g
    contradiction
  intro no
  cases h : decodeUnordered cs v with
  | none => rfl
  | some xs =>
    obtain ⟨ι,f,n,m,k,a,hn,_,_,_,rows,bound,area,all⟩ := (decode_iff_uniform cs v xs).mp h
    obtain ⟨⟨P⟩,e,order,_⟩ := all K
    exact False.elim (no ⟨ι,f,n,m,k,a,hn,rows,bound,area,⟨P,e P⟩,order⟩)

#print axioms raw_valuations
#print axioms raw_compare
#print axioms decode_formula
#print axioms decode_raw
#print axioms decode_iff_uniform
#print axioms decode_none_iff_no_shape

end ExplicitUnorderedAudit

namespace ExplicitUnorderedRegression

open ThreePlane.Exchange.Wreath

theorem base :
    decodeUnordered [] 0 = some [] ∧
    decodeUnordered [] 1 = none ∧
    decodeUnordered [0] 0 = none ∧
    decodeUnordered [0,4,1] 3 = none ∧
    decodeUnordered [1] 1 = some [(2,1)] ∧
    decodeUnordered [4,1] 3 = some [(4,2)] ∧
    decodeUnordered [1,4] 4 = some [(2,1),(3,1)] ∧
    decodeUnordered [4,1] 2 = none ∧
    decodeUnordered [4,1] 5 = none := by decide +kernel

theorem ties :
    decodeUnordered [10] 8 = some [(11,1)] ∧
    decodeUnordered [10,10] 4 = some [(7,2)] ∧
    decodeUnordered [20,1,20] 25 = some [(2,1),(7,2)] ∧
    decodeUnordered [1,18,18] 25 = none ∧
    decodeUnordered [1,9,9] 4 = some [(6,3)] ∧
    decodeUnordered [1,16,16,36] 7 = some [(8,4)] ∧
    decodeUnordered [210,10,210,10] 88 = some [(7,2),(7,2)] := by decide +kernel

theorem two_sixes :
    decodeUnordered [24,4,6,1] 28 = some [(2,1),(3,1),(2,1),(3,1)] ∧
    decodeUnordered [1,4,6,24] 27 = some [(2,1),(3,1),(4,2)] ∧
    decodeUnordered [1,4,24,6] 22 = some [(4,2),(2,1),(3,1)] ∧
    decodeUnordered [6,1,24,4] 21 = some [(4,2),(4,2)] ∧
    decodeUnordered [1,4,6,24] 23 = none := by decide +kernel

theorem validation :
    Unordered.Fits ↑[3,6,11] 2 3 ∧
    Unordered.peel 3 [3,6,11] = [(5,2),(2,1)] ∧
    decodeUnordered [3,6,11] 7 = none ∧
    decodeUnordered [10,3,6] 7 = some [(5,2),(2,1)] ∧
    decodeUnordered [21,35,175,210,350] 10 = some [(12,5)] := by decide +kernel

#print axioms base
#print axioms ties
#print axioms two_sixes
#print axioms validation
end ExplicitUnorderedRegression

namespace ExplicitFieldAudit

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


open ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Intervals ThreePlane.Duality

variable (P : Raw K n m a) (w : Finset (Fin n))

/-- One entry in a chart with identity pivot rows indexed by w. -/
def entry (j : w) (r : Fin n) : E K ι n := by
  classical
  exact if h : ∃! v : Fin n → E K ι n, v ∈ P.val ∧
    ∀ l ∈ w, v l = if l = j.val then 1 else 0 then h.exists.choose r else 0

def L : IntermediateField (F K ι n) (E K ι n) :=
  IntermediateField.adjoin _ (Set.range fun z : ↥w × Fin n => entry P w z.1 z.2)

/-- Minimal independent row set. -/
def chart : Prop := Minimal
  (fun t : Finset (Fin n) => ∀ v ∈ P.val, (∀ i ∈ t, v i = 0) → v = 0) w

theorem entry_eq (j : w) (r : Fin n) : entry P w j r = pivotColumn P.val w j r := by
  classical
  unfold entry pivotColumn DeltaColumn
  split <;> rfl

theorem has_chart : ∃ t, chart P t := exists_minimal_determines P.val

theorem entries (hw : chart P w) :
    w.card = k ∧
    (∀ i j : w, entry P w j i = if i.val = j.val then 1 else 0) ∧
    Submodule.span (E K ι n) (Set.range (entry P w)) = P.val := by
  have u : entry P w = (fun j : w => pivotColumn P.val w j) :=
    funext fun j => funext fun r => entry_eq P w j r
  have d := finrank_span_eq_card (pivotColumns_independent (AlgHom.id (F K ι n) (E K ι n)) hw)
  change finrank (E K ι n)
    (Submodule.span (E K ι n) (Set.range fun j : w => pivotColumn P.val w j)) = _ at d
  rw [span_minimal_columns hw,P.prop.1,Fintype.card_coe] at d
  rw [u]
  exact ⟨d.symm,fun i j => (pivotColumn_spec
    (existsUnique_deltaColumn hw j.property)).2 i i.property,span_minimal_columns hw⟩

variable [CharZero K]

theorem chart_eq (hw : chart P w) : L P w = solutionField (read K n m a P) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨j,r⟩,rfl⟩
    change entry P w j r ∈ IntermediateField.adjoin (F K ι n)
      (Set.range fun t : Finset (Fin n) × Fin n × Fin n => pivotColumn P.val t.1 t.2.1 t.2.2)
    exact IntermediateField.subset_adjoin _ _ ⟨(w,j.val,r),(entry_eq P w j r).symm⟩
  rw [solutionField_eq]
  conv => rhs; rw [← InfiniteGalois.fixedField_fixingSubgroup (L P w)]
  apply IntermediateField.fixedField_le
  intro g hg
  apply mem_point.mpr
  apply Subtype.ext
  let Q := geometricAction K n m a g (read K n m a P)
  let σ : Gal K ι n := g
  change conjugatePlane σ P.val = P.val
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  case refine_2 => exact P.prop.1.trans Q.prop.1.symm
  conv => lhs; rw [← (entries P w hw).2.2]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have eq : entry P w j = pivotColumn (conjugatePlane σ P.val) w j := by
    funext i
    rw [pivotColumn_conjugate,← entry_eq P w j]
    exact ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
      (IntermediateField.subset_adjoin _ _ ⟨(j,i),rfl⟩)).symm
  rw [eq]
  exact pivotColumn_mem _ _ _

variable [Fintype ι] (s : Shape a n m)
def bins (s : Shape a n m) : List ℕ :=
  letI := (read K n m a).finite_iff.mpr (geometric_cell_finite K s).1
  distribution (fun X Y : Raw K n m a =>
    (k : ℤ) - finrank (E K ι n) ↥(X.val ⊓ Y.val)) P

theorem bins_eq : bins P s = flagCounts s (read K n m a P) := by
  have := (geometric_cell_finite K s).1
  have := (read K n m a).finite_iff.mpr (geometric_cell_finite K s).1
  exact distribution_congr
    (d := fun X Y : Raw K n m a => (k : ℤ) - finrank (E K ι n) ↥(X.val ⊓ Y.val))
    (d' := fun X Y => (k : ℤ) - (profile X Y).1)
    (read K n m a) (fun _ _ => rfl) P

section Direct
variable {A B : Type} [Field A] [Field B] [Algebra A B] {N : IntermediateField A B}

theorem lift_index (pos : 0 < finrank A N) (M : IntermediateField A N) :
    finrank M N = Intervals.degree (IntermediateField.lift_le M) := by
  have h : finrank M N * finrank A (IntermediateField.lift M) = finrank A N := by
    rw [← (IntermediateField.liftAlgEquiv M).toLinearEquiv.finrank_eq, mul_comm,
      finrank_mul_finrank]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (h.symm ▸ pos))
    (h.trans (Intervals.degree_mul _).symm)

theorem realize_index (pos : 0 < finrank A N) (v : ℕ) :
    (∃ M : IntermediateField A N, finrank M N = v) ↔
      ∃ M : IntermediateField A B, ∃ h : M ≤ N, Intervals.degree h = v := by
  constructor
  · rintro ⟨M,rfl⟩
    exact ⟨_,_,(lift_index pos M).symm⟩
  rintro ⟨M,h,rfl⟩
  refine ⟨IntermediateField.restrict h,?_⟩
  have e := Intervals.degree_mul h
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (e.symm ▸ pos))
  rw [e,(IntermediateField.restrictAlgEquiv h).toLinearEquiv.finrank_eq, mul_comm,
    finrank_mul_finrank]

theorem normal_isGalois [CharZero A] (M : IntermediateField A B) :
    Normal A M ↔ IsGalois A M := by
  exact ⟨fun _ => IsGalois.mk,fun _ => IsGalois.to_normal⟩

end Direct

/-- Formulation intrinsic to a finite extension T of A. M is directly an intermediate
field between A and T. All 'finrank M T' use Mathlib's native inclusion. -/
def Report {A : Type} [Field A] (T : Type) [Field T] [Algebra A T]
    (D : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  0 < D ∧ finrank A T = D ∧
  (∀ M : IntermediateField A T, finrank A M * finrank M T = D) ∧
  (∀ u v : ℕ, (∃ M : IntermediateField A T, finrank A M = u ∧ finrank M T = v) ↔
    v ∈ sizes xs ∧ u*v = D) ∧
  (∀ M N : IntermediateField A T, M ≤ N ∨ N ≤ M) ∧
  (∀ M N : IntermediateField A T, finrank A M = finrank A N → M = N) ∧
  (∀ M : IntermediateField A T, Normal A M ↔ finrank A M ≤ 2) ∧
  (∀ v, (∃ M : IntermediateField A T, finrank M T = v) ↔ v ∈ sizes xs) ∧
  ((∃ M : IntermediateField A T, M ≠ ⊥ ∧ Normal A M) ↔ xs.getLast? = some (2,1))

section Direct
variable {A B : Type} [Field A] [Field B] [Algebra A B] {N : IntermediateField A B}

theorem lift_mono {X Y : IntermediateField A N}
    (h : IntermediateField.lift X ≤ IntermediateField.lift Y) : X ≤ Y := by
  intro x hx
  exact (IntermediateField.mem_lift x).mp (h ((IntermediateField.mem_lift x).mpr hx))

theorem report_of_ambient [CharZero A] {D : ℕ} {xs : List (ℕ × ℕ)}
    (pos : 0 < D) (d : finrank A N = D)
    (spectrum : ∀ v, (∃ M : IntermediateField A B, ∃ h : M ≤ N, Intervals.degree h = v) ↔
      v ∈ sizes xs)
    (chain : ∀ {X Y : IntermediateField A B}, X ≤ N → Y ≤ N → X ≤ Y ∨ Y ≤ X)
    (unique : ∀ {X Y : IntermediateField A B}, X ≤ N → Y ≤ N → finrank A X = finrank A Y → X = Y)
    (normal : ∀ {X : IntermediateField A B}, X ≤ N → (IsGalois A X ↔ X = ⊥ ∨ finrank A X = 2))
    (quad : (∃ X : IntermediateField A B, X ≤ N ∧ finrank A X = 2) ↔ xs.getLast? = some (2,1)) :
    Report (A := A) N D xs := by
  have product (M : IntermediateField A N) : finrank A M * finrank M N = D :=
    (finrank_mul_finrank A M N).trans d
  have normality (M : IntermediateField A N) : Normal A M ↔ finrank A M ≤ 2 := by
    have p := Nat.pos_of_mul_pos_right (show 0 < finrank A M * finrank M N by rw [product]; exact pos)
    rw [(IntermediateField.liftAlgEquiv M).transfer_normal,normal_isGalois,
      normal (IntermediateField.lift_le M),← IntermediateField.finrank_eq_one_iff,
      ← (IntermediateField.liftAlgEquiv M).toLinearEquiv.finrank_eq]
    omega
  refine ⟨pos,d,product,?_,?_,?_,normality,fun v =>
    (realize_index (d.symm ▸ pos) v).trans (spectrum v),?_⟩
  · intro u v
    rw [← spectrum v,← realize_index (d.symm ▸ pos)]
    constructor
    · rintro ⟨M,rfl,rfl⟩
      exact ⟨⟨M,rfl⟩,product M⟩
    rintro ⟨⟨M,rfl⟩,g⟩
    refine ⟨M,?_,rfl⟩
    have p := Nat.pos_of_mul_pos_left (show 0 < u * finrank M N by rw [g]; exact pos)
    exact Nat.eq_of_mul_eq_mul_right p ((product M).trans g.symm)
  · intro X Y
    exact (chain (IntermediateField.lift_le X) (IntermediateField.lift_le Y)).imp lift_mono lift_mono
  · intro X Y eq
    apply IntermediateField.lift_injective N
    apply unique (IntermediateField.lift_le X) (IntermediateField.lift_le Y)
    rwa [← (IntermediateField.liftAlgEquiv X).toLinearEquiv.finrank_eq,
      ← (IntermediateField.liftAlgEquiv Y).toLinearEquiv.finrank_eq]
  rw [← quad]
  constructor
  · rintro ⟨M,ne,g⟩
    have p := Nat.pos_of_mul_pos_right (show 0 < finrank A M * finrank M N by rw [product]; exact pos)
    have e := (normality M).mp g
    rw [Ne,← IntermediateField.finrank_eq_one_iff] at ne
    exact ⟨_,IntermediateField.lift_le M,
      (IntermediateField.liftAlgEquiv M).toLinearEquiv.finrank_eq.symm.trans (by omega)⟩
  rintro ⟨X,h,g⟩
  have e := (IntermediateField.restrictAlgEquiv h).toLinearEquiv.finrank_eq.symm.trans g
  refine ⟨IntermediateField.restrict h,?_,(normality _).mpr e.le⟩
  rw [Ne,← IntermediateField.finrank_eq_one_iff,e]
  decide

end Direct

theorem raw (hn : n = k+m) (rows : ∀ i, Antitone (a i)) (bound : ∀ i j, a i j ≤ m)
    (area : ∑ i, ∑ j, a i j = k*m) :
    Finite (Raw K n m a) ∧ (∃ t, chart P t) ∧
    ∃ xs, decodeCounts (bins P ⟨hn,rows,bound,area⟩) = some xs ∧
      (sizes xs).Pairwise (fun u v => u < v ∧ u ∣ v) ∧
      ∀ t, chart P t → Report (A := F K ι n) (L P t) (Nat.card (Raw K n m a)) xs := by
  let shape : Shape a n m := ⟨hn,rows,bound,area⟩
  let X := read K n m a P
  have finite := (geometric_cell_finite K shape).1
  have pos : 0 < genericDegree K n m a := Nat.card_pos_iff.mpr ⟨⟨X⟩,finite⟩
  obtain ⟨xs,g,_,counts⟩ := arithmetic_of_shape shape pos
  have dec : decodeCounts (flagCounts shape X) = some xs := by rw [counts,g.decodeCounts]
  refine ⟨(read K n m a).finite_iff.mpr finite,has_chart P,xs,
    by rw [bins_eq]; exact dec,sizes_chain g.parameters,?_⟩
  intro t ht
  rw [chart_eq P t ht,Nat.card_congr (read K n m a)]
  change Report (A := CellField K ι n) (solutionField X) (genericDegree K n m a) xs
  refine report_of_ambient pos (solutionField_degree shape X) ?_ (solution_chain shape X)
    (solution_unique shape X) (solution_galois_iff shape X) (solution_quadratic shape X dec)
  intro v
  constructor
  · rintro ⟨M,h,rfl⟩
    exact solution_degree_mem shape X dec h
  exact fun m => ((solution_degrees shape X dec v).mp m).exists


section Index
variable {A T : Type} [Field A] [Field T] [Algebra A T] {D : ℕ} {xs : List (ℕ × ℕ)}

theorem Report.antitone (r : Report (A := A) T D xs)
    (X Y : IntermediateField A T) : X ≤ Y ↔ finrank Y T ≤ finrank X T := by
  obtain ⟨pos,d,prod,_,chain,_⟩ := r
  have fin : FiniteDimensional A T := Module.finite_of_finrank_pos (d.symm ▸ pos)
  constructor
  · exact IntermediateField.finrank_le_of_le_left
  intro le
  rcases chain X Y with a|b
  · exact a
  exact (IntermediateField.eq_of_le_of_finrank_le' b le).ge

theorem Report.divides (r : Report (A := A) T D xs)
    (X Y : IntermediateField A T) : X ≤ Y ↔ finrank Y T ∣ finrank X T := by
  have pos := Nat.pos_of_mul_pos_left (show 0 < finrank A X * finrank X T by
    rw [r.2.2.1]; exact r.1)
  exact ⟨IntermediateField.finrank_dvd_of_le_left,fun h => (r.antitone X Y).mpr
    (Nat.le_of_dvd pos h)⟩

def Report.classify (r : Report (A := A) T D xs) :
    IntermediateField A T ≃o OrderDual {v // v ∈ sizes xs} := by
  have mem := r.2.2.2.2.2.2.2.1
  let f : IntermediateField A T → OrderDual {v // v ∈ sizes xs} :=
    fun M => OrderDual.toDual ⟨finrank M T,(mem _).mp ⟨M,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro M N e
      have h : finrank M T = finrank N T :=
        congrArg (fun z => (OrderDual.ofDual z).val) e
      exact le_antisymm ((r.antitone M N).mpr h.ge) ((r.antitone N M).mpr h.le)
    intro z
    obtain ⟨M,e⟩ := (mem _).mpr (OrderDual.ofDual z).prop
    exact ⟨M,congrArg OrderDual.toDual (Subtype.ext e)⟩
  exact ⟨Equiv.ofBijective f bij,fun {M N} => (r.antitone M N).symm⟩

theorem Report.count (r : Report (A := A) T D xs)
    (valid : ∀ b ∈ xs, 1 ≤ b.2 ∧ 2*b.2 ≤ b.1) :
    Nat.card (IntermediateField A T) = (sizes xs).length := by
  have nd : (sizes xs).Nodup := by
    exact (sizes_chain valid).imp fun h => h.1.ne
  have e : {v // v ∈ sizes xs} ≃ ↥(sizes xs).toFinset :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  have a : Nat.card (IntermediateField A T) = Nat.card {v // v ∈ sizes xs} :=
    Nat.card_congr r.classify.toEquiv
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup nd]

end Index

/-- Nonvacuity, including degrees one and two, over arbitrary constants. -/
theorem realize (K : Type) [Field K] [CharZero K] (xs : List (ℕ × ℕ))
    (valid : ∀ b ∈ xs, 1 ≤ b.2 ∧ 2*b.2 ≤ b.1) :
    ∃ (ι : Type) (_ : Fintype ι) (n m k : ℕ) (a : ι → Fin k → ℕ)
      (_ : Shape a n m) (P : Raw K n m a) (w : Finset (Fin n)),
      chart P w ∧ Report (A := F K ι n) (L P w) (towerDegree xs) xs := by
  obtain ⟨_,_,_,π,t⟩ := tower_exists xs valid
  obtain ⟨ι,_,n,m,k,a,s,_,_,_,all⟩ := (arithmetic_classification π).mp t.full
  obtain ⟨_,⟨_,act⟩,_⟩ := all K
  have g := t.transfer act.symm
  obtain ⟨X⟩ := g.full.nonempty
  let P := (read K n m a).symm X
  obtain ⟨_,⟨w,hw⟩,ys,dec,_,reports⟩ := raw P s.size s.rows s.bound s.area
  refine ⟨ι,inferInstance,n,m,k,a,s,P,w,hw,?_⟩
  rw [bins_eq] at dec
  have eq : ys = xs := ((arithmetic_decode_flags s _ _).mp dec).unique g
  rw [← g.degree,← Nat.card_congr (read K n m a),← eq]
  exact reports w hw

#print axioms Report.classify
#print axioms Report.count
#print axioms realize
#print axioms raw
#print axioms chart_eq
#print axioms solutionInterval
#print axioms solution_galois
#print axioms Tower.normal_index
end ExplicitFieldAudit

/- A second proof computes the field automorphisms via the set of
embeddings and tests singleton bins directly. -/
namespace IndependentFieldAuto

open Equiv ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Exchange.Wreath.Intervals Module

variable {G F E Ω : Type} [Group G] [Field F] [Field E] [Algebra F E] [IsGalois F E]

theorem card_via_embeddings [Finite Ω] {π : (E ≃ₐ[F] E) →* Perm Ω} (x : Ω)
    (tr : ∀ a b, ∃ g, π g a = b) (op : IsOpen (point π x : Set (E ≃ₐ[F] E))) :
    Nat.card (↥(fieldOf π x) ≃ₐ[F] ↥(fieldOf π x)) =
      Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} := by
  let M := fieldOf π x
  have : Nonempty Ω := ⟨x⟩
  have deg : finrank F M = Nat.card Ω := field_degree tr op
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (deg.symm ▸ Nat.card_pos)
  choose d hd using (tr x)
  let f : Ω → (M →ₐ[F] E) := fun y => (d y).toAlgHom.comp M.val
  have inj : Function.Injective f := by
    intro y z h
    have k : (d z)⁻¹ * d y ∈ M.fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      intro u hu
      exact (d z).symm_apply_eq.mpr (DFunLike.congr_fun h ⟨u,hu⟩)
    rw [show M.fixingSubgroup = point π x from fixing op,mem_point,map_mul,map_inv,
      Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq,hd,hd] at k
    exact k
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,
    (Nat.card_le_card_of_injective f inj).antisymm ((card_algHom_le_finrank F M E).trans_eq deg)⟩
  have acts (g : E ≃ₐ[F] E) (y : Ω) (z : M) : f (π g y) z = g (f y z) := by
    have rel : π ((d (π g y))⁻¹ * (g * d y)) x = x := by
      rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq,map_mul,
        Perm.mul_apply,hd,hd]
    have k := (IntermediateField.mem_fixedField_iff _ _).mp z.prop _ (mem_point.mpr rel)
    exact ((d (π g y)).symm_apply_eq.mp k).symm
  have iff (y : Ω) : (∀ g, π g x = x → π g y = y) ↔ ∀ z, f y z ∈ M := by
    constructor
    · intro fix z
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g hg
      rw [← acts,fix g hg]
    intro sub g hg
    apply inj
    apply AlgHom.ext
    intro z
    rw [acts]
    exact (IntermediateField.mem_fixedField_iff _ _).mp (sub z) g hg
  let T := {y : Ω // ∀ g, π g x = x → π g y = y}
  let step (y : T) : M →ₐ[F] M :=
    (f y.val).codRestrict M.toSubalgebra ((iff y.val).mp y.prop)
  let aut (y : T) : M ≃ₐ[F] M :=
    AlgEquiv.ofBijective (step y) ⟨(step y).injective,
      (LinearMap.injective_iff_surjective (f := (step y).toLinearMap)).mp (step y).injective⟩
  suffices Function.Bijective aut from (Nat.card_congr (Equiv.ofBijective aut this)).symm
  constructor
  · intro y z h
    apply Subtype.ext
    apply inj
    apply AlgHom.ext
    intro w
    exact congrArg Subtype.val (DFunLike.congr_fun h w)
  intro u
  obtain ⟨y,hy⟩ := bij.2 (M.val.comp u.toAlgHom)
  have fix := (iff y).mpr (fun z => by rw [hy]; exact (u z).prop)
  exact ⟨⟨y,fix⟩,AlgEquiv.ext fun z => Subtype.ext (DFunLike.congr_fun hy z)⟩

#print axioms card_via_embeddings

variable {π : G →* Perm Ω} {xs : List (ℕ × ℕ)} {z : Ω → Ω → ℕ}

theorem fixed_row (a : Numbering π xs z) (x y : Ω) :
    (∀ g, π g x = x → π g y = y) ↔ multiplicity z x (z x y) = 1 := by
  constructor
  · intro h
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨y,rfl⟩,fun v => ?_⟩
    obtain ⟨g,hg,t⟩ := (a.orbit x y x v.val).mpr v.prop.symm
    exact Subtype.ext (t.symm.trans (h g hg))
  intro e g hg
  have := (Nat.card_eq_one_iff_unique.mp e).1
  have eq : z x (π g y) = z x y := (a.orbit x (π g y) x y).mp
    ⟨g⁻¹,by rw [map_inv,Perm.inv_def,Equiv.symm_apply_eq,hg],by simp⟩
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨π g y,eq⟩ : {u // z x u = z x y}) ⟨y,rfl⟩)

variable {Q I Λ : Type} [Group Q] [Fintype Λ]
    {q : Q →* Perm I} {j : ℕ} {w : I → I → ℕ} {e : Ω ≃ I × Letters.Subsets Λ j}

theorem unit_label (a : Numbering q xs w) (e : Ω ≃ I × Letters.Subsets Λ j)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (x : Ω) {u : ℕ} (hu : 0 < u) :
    multiplicity (stepNumber e w) x u = 1 ↔ u = j ∧ Fintype.card Λ = 2*j := by
  constructor
  · intro eq
    by_cases lb : u ≤ j
    · rw [a.count_first e x u lb] at eq
      have first := Nat.choose_eq_one_iff.mp
        (Nat.dvd_one.mp (show j.choose u ∣ 1 from ⟨_,eq.symm⟩))
      have second := Nat.choose_eq_one_iff.mp
        (Nat.dvd_one.mp (show (Fintype.card Λ - j).choose u ∣ 1 from
          ⟨_,eq.symm.trans (Nat.mul_comm _ _)⟩))
      omega
    rw [show u = j+(u-j-1+1) by omega,a.count_across] at eq
    have n := Nat.choose_eq_one_iff.mp
      (Nat.dvd_one.mp (show (Fintype.card Λ).choose j ∣ 1 from ⟨_,eq.symm⟩))
    omega
  rintro ⟨rfl,b⟩
  rw [a.count_first e x u le_rfl,show Fintype.card Λ - u = u by omega,
    Nat.choose_self,one_mul]

theorem card_from_orbits (h : Tower π xs) (x : Ω) :
    Nat.card {y : Ω // ∀ g, π g x = x → π g y = y} =
      if (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false then 2 else 1 := by
  classical
  obtain ⟨t,a⟩ := h.numbering
  cases a with
  | point one =>
    obtain ⟨p,hp⟩ := one
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨x,fun _ eq => eq⟩,fun y =>
      Subtype.ext ((hp y.val).trans (hp x).symm)⟩
  | @layer _ _ Q I Λ _ _ _ _ _ q k d ys u prev lo hi stage =>
    let A := Numbering.layer prev lo hi stage
    let X := {y : Ω // ∀ g, π g x = x → π g y = y}
    let p : X := ⟨x,fun _ eq => eq⟩
    have any (t : X) (ne : t ≠ p) :
        stepNumber d u x t.val = k ∧ Fintype.card Λ = 2*k := by
      have nz : 0 < stepNumber d u x t.val :=
        Nat.pos_of_ne_zero (fun eq => ne (Subtype.ext ((A.zero _ _).mp eq).symm))
      exact (unit_label prev d lo hi x nz).mp ((fixed_row A x t.val).mp t.prop)
    simp only [List.head?_cons,Option.map_some,Option.getD_some,decide_eq_true_eq]
    split
    · rename_i bal
      have card := (unit_label prev d lo hi x lo).mpr ⟨rfl,bal⟩
      obtain ⟨y,only⟩ := Nat.card_eq_one_iff_exists.mp card
      have fix : ∀ g, π g x = x → π g y.val = y.val :=
        (fixed_row A _ _).mpr (by rw [y.prop]; exact card)
      apply (Nat.card_eq_two_iff' p).mpr
      refine ⟨⟨y.val,fix⟩,fun eq => ?_,fun v ne => ?_⟩
      · have q : y.val = x := congrArg Subtype.val eq
        have eq1 := (A.zero x y.val).mpr q.symm
        exact (Nat.ne_of_gt lo) (y.prop.symm.trans eq1)
      have same := congrArg Subtype.val (only ⟨v.val,(any v ne).1⟩)
      exact Subtype.ext same
    rename_i no
    exact Nat.card_eq_one_iff_exists.mpr ⟨p,fun v => Classical.byContradiction fun ne =>
      no (any v ne).2⟩

#print axioms card_from_orbits

open ThreePlane ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

theorem independently (s : Shape a n m) (P : ↥(solutions (geometricCell K ι n) a m))
    (dec : decodeCounts (flagCounts s P) = some xs) :
    Nat.card (↥(solutionField P) ≃ₐ[CellField K ι n] ↥(solutionField P)) =
      if (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false then 2 else 1 := by
  have t := (arithmetic_decode_flags s P xs).mp dec
  have := t.full.finite
  rw [solutionField_eq,card_via_embeddings P t.full.transitive (point_open P)]
  exact card_from_orbits t P

#print axioms independently

end IndependentFieldAuto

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
    ``ExplicitTestAudit.remaining,
    ``ExplicitTestAudit.cube_lower,
    ``ExplicitTestAudit.sharp,
    ``ExplicitTestAudit.both,
    ``ExplicitArithmeticAudit.field,
    ``ExplicitArithmeticAudit.read_val,
    ``ExplicitArithmeticAudit.actual,
    ``ExplicitArithmeticAudit.moves,
    ``ExplicitArithmeticAudit.fixed,
    ``ExplicitArithmeticAudit.paired_iff,
    ``ExplicitArithmeticAudit.paired_lifts,
    ``ExplicitArithmeticAudit.ranks,
    ``ExplicitArithmeticAudit.comparison,
    ``ExplicitArithmeticAudit.forward,
    ``ExplicitArithmeticAudit.classification,
    ``IndependentPrimary.sizes,
    ``IndependentPrimary.all_choices,
    ``IndependentPrimary.allowed_card,
    ``IndependentPrimary.realized,
    ``IndependentPrimary.excludes_empty,
    ``IndependentPrimary.all_incidence,
    ``IndependentPrimary.empty_flags,
    ``IndependentPrimary.specific,
    ``IndependentPrimary.specific_both,
    ``ExplicitUnorderedAudit.decode_formula,
    ``ExplicitUnorderedAudit.decode_raw,
    ``ExplicitUnorderedAudit.decode_iff_uniform,
    ``ExplicitUnorderedAudit.decode_none_iff_no_shape,
    ``ExplicitUnorderedAudit.raw_compare,
    ``ExplicitUnorderedAudit.raw_valuations,
    ``ExplicitUnorderedRegression.base,
    ``ExplicitUnorderedRegression.ties,
    ``ExplicitUnorderedRegression.two_sixes,
    ``ExplicitUnorderedRegression.validation,
    ``ExplicitFieldAudit.col_eq,
    ``ExplicitFieldAudit.read_val,
    ``ExplicitFieldAudit.has_chart,
    ``ExplicitFieldAudit.entry_eq,
    ``ExplicitFieldAudit.entries,
    ``ExplicitFieldAudit.chart_eq,
    ``ExplicitFieldAudit.bins_eq,
    ``ExplicitFieldAudit.lift_index,
    ``ExplicitFieldAudit.realize_index,
    ``ExplicitFieldAudit.report_of_ambient,
    ``ExplicitFieldAudit.raw,
    ``ExplicitFieldAudit.Report.classify,
    ``ExplicitFieldAudit.Report.count,
    ``ExplicitFieldAudit.Report.antitone,
    ``ExplicitFieldAudit.Report.divides,
    ``ExplicitFieldAudit.realize,
    ``IndependentFieldAuto.card_via_embeddings,
    ``IndependentFieldAuto.fixed_row,
    ``IndependentFieldAuto.unit_label,
    ``IndependentFieldAuto.card_from_orbits,
    ``IndependentFieldAuto.independently,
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
    ``ThreePlane.Exchange.Wreath.Tower.pair_index,
    ``ThreePlane.Exchange.Wreath.Tower.pair_closed_iff,
    ``ThreePlane.Exchange.Wreath.Tower.pairs_suffice,
    ``ThreePlane.Exchange.Wreath.Tower.member,
    ``ThreePlane.Exchange.Wreath.Tower.triple_closed,
    ``ThreePlane.Exchange.Wreath.Full.triples_suffice,
    ``ThreePlane.Exchange.Wreath.flag_pair_closure,
    ``ThreePlane.Exchange.Wreath.incidence_pair_closure,
    ``ThreePlane.Exchange.Wreath.decoded_pair_index,
    ``ThreePlane.Exchange.Wreath.Numbering.coordinates,
    ``ThreePlane.Exchange.Wreath.Exact.mixed_triple,
    ``ThreePlane.Exchange.Wreath.Coordinates.subset_coordinates,
    ``ThreePlane.Exchange.Wreath.Coordinates.layer,
    ``ThreePlane.Exchange.Wreath.Coordinates.triple_layer,
    ``ThreePlane.Exchange.Wreath.Tower.table,
    ``ThreePlane.Exchange.Wreath.OneBit.complete_iff,
    ``ThreePlane.Exchange.Wreath.optimal_tests,
    ``ThreePlane.Exchange.Wreath.test_lower_bound,
    ``ThreePlane.Exchange.Wreath.minimal_tests_iff,
    ``ThreePlane.Exchange.Wreath.QueryTree.lower_bound,
    ``ThreePlane.Exchange.Wreath.QueryTree.distinct_lower_bound,
    ``ThreePlane.Exchange.Wreath.QueryTree.lower_everywhere,
    ``ThreePlane.Exchange.Wreath.optimal_tree,
    ``ThreePlane.Exchange.Wreath.BitTable.optimal,
    ``ThreePlane.Exchange.Wreath.BitTable.adaptive,
    ``ThreePlane.Exchange.Wreath.Tower.optimal,
    ``ThreePlane.Exchange.Wreath.decoded_test_count,
    ``ThreePlane.Exchange.Wreath.Tower.normalizer_index,
    ``ThreePlane.Exchange.Wreath.Tower.conjugates,
    ``ThreePlane.Exchange.Wreath.Tower.normal_in_pairClosure_iff,
    ``ThreePlane.Exchange.Wreath.decoded_normalizer,
    ``ThreePlane.Exchange.Wreath.Exact.fiber_same,
    ``ThreePlane.Exchange.Wreath.Numbering.unique,
    ``ThreePlane.Exchange.Wreath.Numbering.identify,
    ``ThreePlane.Exchange.Wreath.Numbering.identical,
    ``ThreePlane.Exchange.Wreath.OrderedNumbers.label,
    ``ThreePlane.Exchange.Wreath.Tower.normalizer,
    ``ThreePlane.Exchange.Wreath.Tower.symmetric_index,
    ``ThreePlane.Exchange.Wreath.Numbering.conjugates,
    ``ThreePlane.Exchange.Wreath.OrderedNumbers.compatible_count,
    ``ThreePlane.Exchange.Wreath.OrderedNumbers.mem_compatible,
    ``ThreePlane.Exchange.Wreath.OrderedNumbers.identify,
    ``ThreePlane.Exchange.Wreath.ordered_flag_numbers,
    ``ThreePlane.Exchange.Wreath.decoded_subgroups,
    ``ThreePlane.Exchange.Letters.Johnson.intrinsic,
    ``ThreePlane.Exchange.Letters.Johnson.normalizer_preserves,
    ``ThreePlane.Place.schubert_rank_queries,
    ``ThreePlane.Exchange.SameAction.of_inclusions,
    ``ThreePlane.Exchange.SameAction.of_image_iff,
    ``ThreePlane.Exchange.SameRanks.of_fieldImage,
    ``ThreePlane.Exchange.SameRanks.flag_action,
    ``ThreePlane.Exchange.extend_flag_ranks,
    ``ThreePlane.Exchange.closed_flag_comparison,
    ``ThreePlane.Exchange.arithmetic_flag_rank_table,
    ``ThreePlane.Exchange.flag_extension,
    ``ThreePlane.Exchange.flag_constants_profile,
    ``ThreePlane.Exchange.flag_constants,
    ``ThreePlane.Exchange.incidence_flag_ranks,
    ``ThreePlane.Exchange.arithmetic_incidence_rank_table,
    ``ThreePlane.Exchange.incidence_constants_of_flags,
    ``ThreePlane.Exchange.incidence_constants,
    ``ThreePlane.Place.arithmetic_degree,
    ``ThreePlane.Place.arithmetic_of_shape,
    ``ThreePlane.Place.arithmetic_full,
    ``ThreePlane.Place.arithmetic_tower,
    ``ThreePlane.Place.arithmetic_decode_flags,
    ``ThreePlane.Place.arithmetic_decode_incidence,
    ``ThreePlane.Place.arithmetic_fixed_constants,
    ``ThreePlane.Place.arithmetic_kernel,
    ``ThreePlane.Place.arithmetic_regular,
    ``ThreePlane.Place.arithmetic_splitting,
    ``ThreePlane.Place.arithmetic_rank_queries,
    ``ThreePlane.Place.arithmetic_classification,
    ``ThreePlane.Place.arithmetic_occurs_iff,
    ``ThreePlane.Place.arithmetic_recovery,
    ``ThreePlane.Place.arithmetic_independent,
    ``ThreePlane.Place.arithmetic_intersection,
    ``ThreePlane.Exchange.Wreath.Unordered.interval,
    ``ThreePlane.Exchange.Wreath.Unordered.high_middle,
    ``ThreePlane.Exchange.Wreath.Unordered.high_last,
    ``ThreePlane.Exchange.Wreath.Unordered.no_second,
    ``ThreePlane.Exchange.Wreath.Unordered.no_tail,
    ``ThreePlane.Exchange.Wreath.Unordered.two_bounds,
    ``ThreePlane.Exchange.Wreath.Unordered.repeated_only,
    ``ThreePlane.Exchange.Wreath.Unordered.fits_bag,
    ``ThreePlane.Exchange.Wreath.Unordered.head,
    ``ThreePlane.Exchange.Wreath.Unordered.injective,
    ``ThreePlane.Exchange.Wreath.Unordered.iff_expand,
    ``ThreePlane.Exchange.Wreath.Unordered.pick_correct,
    ``ThreePlane.Exchange.Wreath.Unordered.peel_correct,
    ``ThreePlane.Exchange.Wreath.Unordered.decode_correct,
    ``ThreePlane.Exchange.Wreath.Unordered.decode_expanded,
    ``ThreePlane.Exchange.Wreath.Unordered.decode_none,
    ``ThreePlane.Exchange.Wreath.Unordered.proposals_bound,
    ``ThreePlane.Exchange.Wreath.Tower.unordered_iff,
    ``ThreePlane.Exchange.Wreath.Tower.unordered_order,
    ``ThreePlane.Exchange.Wreath.Tower.unordered_alternatives,
    ``ThreePlane.Exchange.Wreath.Tower.unordered_count,
    ``ThreePlane.Exchange.Wreath.towerStats_eq,
    ``ThreePlane.Exchange.Wreath.towerTwos_eq,
    ``ThreePlane.Exchange.Wreath.compress_eq_some_iff,
    ``ThreePlane.Exchange.Wreath.compress_eq_none_iff,
    ``ThreePlane.Exchange.Wreath.compress_eq_none_iff_no_tower,
    ``ThreePlane.Exchange.Wreath.Tower.compress,
    ``ThreePlane.Exchange.Wreath.twos_separate,
    ``ThreePlane.Exchange.Wreath.Tower.pairs_twos_iff,
    ``ThreePlane.Exchange.Wreath.Full.same_iff_pairs_twos,
    ``ThreePlane.Exchange.Wreath.decodeUnordered_eq_some_iff,
    ``ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff,
    ``ThreePlane.Exchange.Wreath.decodeUnordered_eq_none_iff_no_tower,
    ``ThreePlane.Exchange.Wreath.Tower.decode_unordered,
    ``ThreePlane.Exchange.Wreath.Tower.unordered_twos,
    ``ThreePlane.Place.schubert_unordered_compare,
    ``ThreePlane.Place.schubert_unordered,
    ``ThreePlane.Place.schubert_decode_unordered,
    ``ThreePlane.Place.schubert_unordered_iff,
    ``ThreePlane.Place.schubert_unordered_none,
    ``ThreePlane.Place.arithmetic_regular_realization,
    ``ThreePlane.Place.arithmetic_splitting_degree,
    ``ThreePlane.Exchange.Wreath.Intervals.class_mul,
    ``ThreePlane.Exchange.Wreath.Intervals.block_le,
    ``ThreePlane.Exchange.Wreath.Intervals.block_rel,
    ``ThreePlane.Exchange.Wreath.Intervals.fieldIso,
    ``ThreePlane.Exchange.Wreath.Intervals.atBlock_fixing,
    ``ThreePlane.Exchange.Wreath.Intervals.block_degree,
    ``ThreePlane.Exchange.Wreath.Intervals.degree_mul,
    ``ThreePlane.Exchange.Wreath.Intervals.comparable,
    ``ThreePlane.Exchange.Wreath.Intervals.all_degrees,
    ``ThreePlane.Exchange.Wreath.Intervals.degrees,
    ``ThreePlane.Exchange.Wreath.Intervals.half_iff,
    ``ThreePlane.Exchange.Wreath.Intervals.automorphisms,
    ``ThreePlane.Exchange.Wreath.Tower.sizes_iff,
    ``ThreePlane.Exchange.Wreath.sizes_chain,
    ``ThreePlane.Exchange.Wreath.Tower.sizes_sorted,
    ``ThreePlane.Exchange.Wreath.Tower.normal_bound,
    ``ThreePlane.Exchange.Wreath.Tower.normal_index,
    ``ThreePlane.Exchange.Wreath.Tower.normal_iff,
    ``ThreePlane.Exchange.Wreath.Tower.proper_normal_iff,
    ``ThreePlane.Exchange.Wreath.Tower.normalClosure_index,
    ``ThreePlane.Exchange.Wreath.Tower.fixed_count,
    ``ThreePlane.Place.solutionField_eq,
    ``ThreePlane.Place.solutionField_degree,
    ``ThreePlane.Place.solutionInterval,
    ``ThreePlane.Place.solution_chain,
    ``ThreePlane.Place.solution_unique,
    ``ThreePlane.Place.solution_degrees,
    ``ThreePlane.Place.solution_degree_mem,
    ``ThreePlane.Place.solution_quadratic,
    ``ThreePlane.Place.solution_galois_iff,
    ``ThreePlane.Place.solution_galois,
    ``ThreePlane.Place.solution_automorphisms,
    ``ThreePlane.Place.schubert_solution_field,
    ``ThreePlane.Place.solution_automorphisms_row,
    ``ThreePlane.Exchange.Wreath.Tower.fixed_count_valency,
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

/- Separate per-result provenance, and full dependency graphs starting
at all safe project declarations, including those outside the theorem list. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  let roots := [`ThreeGlobal,`ThreeBridge,`ThreeFlags,`ThreeTest,`ThreePlane,`ThreeCover,`Schubert]
  let mut projects : NameSet := {}
  let mut proto : NameMap ConstantInfo := {}
  let mut dup : Nat := 0
  let mut unsupported : NameSet := {}
  let mut safe : NameSet := {}
  let mut nt : Nat := 0
  for src in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf src) do continue
    projects := projects.insert src
    for ci in data.constants do
      if ci.isAxiom then throwError "Project axiom {ci.name}"
      if let some prev := proto.find? ci.name then
        dup := dup + 1
        if prev.type != ci.type || !ci.isTheorem || !prev.isTheorem then
          throwError "Inspect duplicate {ci.name} same type {prev.type == ci.type}, both theorem {ci.isTheorem && prev.isTheorem}"
      else
        proto := proto.insert ci.name ci
        if ci.isUnsafe || ci.isPartial then
          unsupported := unsupported.insert ci.name
        else
          safe := safe.insert ci.name
          if ci.isTheorem then nt := nt + 1
  logInfo m!"Modules {projects.size} unique safe {safe.size} of which theorem {nt} duplicates {dup} excluded {unsupported.size} ({unsupported.toList})"
  let principal := [``ThreePlane.Exchange.rankConstruction,``ThreePlane.Exchange.Problem.full,``ThreePlane.Place.schubert_full,``ThreePlane.Place.schubert_classification,``ThreePlane.Exchange.Realize.realize_both,``ThreePlane.Place.arithmetic_classification,``ThreePlane.Place.schubert_unordered_iff,``ThreePlane.Place.schubert_solution_field]
  let reveals := [``ThreePlane.Exchange.PacketChart.uniform_orientation,``ThreePlane.Exchange.PacketChart.test_inside,``ThreePlane.Exchange.PacketChart.test_outside,``ThreePlane.Exchange.PacketChart.specialize_inside,``ThreePlane.Exchange.PacketChart.specialize_outside,``ThreePlane.Exchange.Branch.RankDivisor.at_left,``ThreePlane.Exchange.Branch.RankDivisor.at_right,``ThreePlane.Exchange.PacketChart.DivisorAt.exterior_dependent,``ThreePlane.Exchange.Obstruction.SideTest.mutual_impossible,``ThreePlane.Exchange.RankIncidence.toData,``ThreePlane.Exchange.Wreath.Signed.color_stage,``ThreePlane.Exchange.packet_bridge,``ThreePlane.Bridge.incidence_equivariant,``ThreePlane.Place.schubert_full_small,``ThreePlane.Place.schubert_chain] ++ principal
  for root in principal do
    let mut todo : Array Name := #[root]
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    while let some k := todo.back? do
      todo := todo.pop
      if seen.contains k || !(safe.contains k) then continue
      let some ci := ker.find? k | throwError "Missing {k}"
      let some idx := env.getModuleIdxFor? k | throwError "No module {k}"
      let src := env.header.moduleNames[idx.toNat]!
      seen := seen.insert k
      mods := mods.insert src
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    if root == ``ThreePlane.Place.schubert_full &&
        !(seen.contains ``ThreePlane.Exchange.rankConstruction) then
      throwError "The unconditional forward proof was not reached"
    if root == ``ThreePlane.Exchange.Realize.realize_both &&
        seen.contains ``ThreePlane.Exchange.rankConstruction then
      throwError "Realization now depends on forward classification"
    logInfo m!"{root} reached {seen.size} in {mods.size} incl {reveals.filter (fun n => seen.contains n)}"
  let mut todo := safe.toList.toArray
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  while let some k := todo.back? do
    todo := todo.pop
    if seen.contains k then continue
    if unsupported.contains k then throwError "Unsafe or partial project dependency {k}"
    let some ci := ker.find? k | throwError "Missing {k}"
    seen := seen.insert k
    if ci.isAxiom then ax := ax.insert k
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for v in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains v do throwError "Unexpected {v}"
  logInfo m!"Safe plus external dependencies {seen.size} with axioms {ax.toList}"
