module

public import ThreeGlobal.PairFrames
public import ThreeGlobal.PairGood

/-!
# Two subrepresentations on a family of flag arms

Each arm has one vertex in every dimension and a final arrow into a
common ambient vertex. A pair of subrepresentations has two subspaces
at each vertex and uses the same matrices on every arrow.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open Matrix

variable {n k : ℕ} {ι A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- A subrepresentation of one flag arm with specified central subspace. -/
@[ext] structure Chain (h : Fin (n + 1) → ℕ) (ar : Arrows n A)
    (H : Submodule A (Fin n → A)) where
  W : (j : Fin (n + 1)) → Submodule A (Fin j.val → A)
  good : ∀ j, Good (h j) (W j)
  step : ∀ j : Fin n, Carries (ar.step j) (W j.castSucc) (W j.succ)
  terminal : Carries ar.terminal (W (Fin.last n)) H

namespace Chain

variable {h : Fin (n + 1) → ℕ} {ar : Arrows n A} {H : Submodule A (Fin n → A)}

/-- Extending the scalars of the subspaces preserves all arrow conditions. -/
def map (f : A →+* B) (c : Chain h ar H) :
    Chain h (ar.map f) (extend f H) where
  W j := extend f (c.W j)
  good j := (c.good j).extend f
  step j := (c.step j).extend f
  terminal := c.terminal.extend f

/-- The composite of the arrows sends each chosen subspace to the center. -/
theorem comp (c : Chain h ar H) (j : Fin (n + 1)) : Carries (ar.comp j) (c.W j) H := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [Arrows.comp_last]
    exact c.terminal
  | cast i ih =>
    rw [Arrows.comp_castSucc]
    intro x hx
    rw [← Matrix.mulVec_mulVec]
    exact ih _ (c.step i x hx)

end Chain

/-- A family of arms carrying two simultaneous subrepresentations. -/
@[ext] structure ChainPair (h : ι → Fin (n + 1) → ℕ) (k : ℕ) (A : Type) [CommRing A] where
  ar : ι → Arrows n A
  H : Submodule A (Fin n → A)
  P : Submodule A (Fin n → A)
  goodH : Good k H
  goodP : Good k P
  left : ∀ i, Chain (h i) (ar i) H
  right : ∀ i, Chain (h i) (ar i) P

variable {h : ι → Fin (n + 1) → ℕ}

namespace ChainPair

theorem ext_data {x y : ChainPair h k A} (ha : x.ar = y.ar) (hH : x.H = y.H)
    (hP : x.P = y.P) (hl : ∀ i, (x.left i).W = (y.left i).W)
    (hr : ∀ i, (x.right i).W = (y.right i).W) : x = y := by
  cases x with
  | mk a H P hH₁ hP₁ l r =>
    cases y with
    | mk b H' P' hH₂ hP₂ l' r' =>
      dsimp only at ha hH hP hl hr
      subst b H' P'
      have he : l = l' := funext fun i => Chain.ext (hl i)
      have he' : r = r' := funext fun i => Chain.ext (hr i)
      subst l' r'
      rfl

/-- When each chain above the first object is unique, the common
arrows and the two central planes determine the whole pair. -/
theorem ext_subsingleton {x y : ChainPair h k A} (ha : x.ar = y.ar) (hH : x.H = y.H)
    (hP : x.P = y.P) (hl : ∀ i, Subsingleton (Chain (h i) (x.ar i) x.H))
    (hr : ∀ i, Subsingleton (Chain (h i) (x.ar i) x.P)) : x = y := by
  cases x with
  | mk a H P hH₁ hP₁ l r =>
    cases y with
    | mk b H' P' hH₂ hP₂ l' r' =>
      dsimp only at ha hH hP hl hr
      subst b H' P'
      have he : l = l' := funext fun i => (hl i).elim _ _
      have he' : r = r' := funext fun i => (hr i).elim _ _
      subst l' r'
      rfl

def map (f : A →+* B) (z : ChainPair h k A) : ChainPair h k B where
  ar i := (z.ar i).map f
  H := extend f z.H
  P := extend f z.P
  goodH := z.goodH.extend f
  goodP := z.goodP.extend f
  left i := (z.left i).map f
  right i := (z.right i).map f

theorem map_id (z : ChainPair h k A) : z.map (RingHom.id A) = z :=
  ext_data rfl (extend_id _) (extend_id _)
    (fun _ => funext fun _ => extend_id _) (fun _ => funext fun _ => extend_id _)

theorem map_comp (g : B →+* C) (f : A →+* B) (z : ChainPair h k A) :
    z.map (g.comp f) = (z.map f).map g :=
  ext_data rfl (extend_comp g f _) (extend_comp g f _)
    (fun _ => funext fun _ => extend_comp g f _) (fun _ => funext fun _ => extend_comp g f _)

end ChainPair

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K A] [Algebra K B]

/-- Simultaneous lifts of an assigned pair with its common arrows. -/
abbrev ChainLifts (z : ChainPair h k L) (w : A →ₐ[K] L) :=
  {p : ChainPair h k A // p.map w.toRingHom = z}

namespace ChainLifts

variable {z : ChainPair h k L} {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

def map (p : ChainLifts z w) (f : A →ₐ[K] B) (hf : w'.comp f = w) : ChainLifts z w' :=
  ⟨p.val.map f.toRingHom, by
    rw [← ChainPair.map_comp]
    change p.val.map (w'.comp f).toRingHom = z
    rw [hf, p.property]⟩

/-- The open condition on the reduced chains suffices for all pointed lifts. -/
theorem arrows_open [IsLocalHom w] (p : ChainLifts z w)
    (hz : ∀ i j, IsUnit (leading j ((z.ar i).comp j)).det)
    (i : ι) (j : Fin (n + 1)) : IsUnit (leading j ((p.val.ar i).comp j)).det := by
  have hu := hz i j
  rw [← p.property] at hu
  change IsUnit (leading j (((p.val.ar i).map w.toRingHom).comp j)).det at hu
  rw [Arrows.comp_map] at hu
  apply (isUnit_map_iff w _).mp
  change IsUnit (w.toRingHom (leading j ((p.val.ar i).comp j)).det)
  rw [RingHom.map_det]
  exact hu

end ChainLifts

end ThreePlane.Pair
