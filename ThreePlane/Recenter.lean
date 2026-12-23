module

public import ThreePlane.AffinePoint

/-!
A graph chart can be based at any plane complementary to its fixed
kernel. Changing that base plane only changes the column coordinates.
All points use one and the same unreduced polynomial ring quotient.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {L V W I J τ : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W]
  {H P Q : Submodule L V}

/-- Inverse of the restriction of f to the plane P, when the restriction
is an isomorphism. The equation is recorded as a right inverse. -/
structure SectionAt (f : V →ₗ[L] W) (P : Submodule L V) where
  inv : W ≃ₗ[L] P
  right : ∀ w : W, f (inv w) = w

variable {f : V →ₗ[L] W}

def sectionAt [FiniteDimensional L V] [FiniteDimensional L W] (f : V →ₗ[L] W)
    (P : Submodule L V) (h : finrank L P = finrank L W) (hi : Function.Injective (f.domRestrict P)) :
    SectionAt f P :=
  let g := LinearEquiv.ofBijective (f.domRestrict P)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩
  ⟨g.symm, fun w => g.apply_symm_apply w⟩

namespace SectionAt

variable (s : SectionAt f H) (t : SectionAt f P)

theorem left (x : P) : t.inv (f x) = x := by
  obtain ⟨w,rfl⟩ := t.inv.surjective x
  rw [t.right]

def proj : End L V := P.subtype.comp (t.inv.toLinearMap.comp f)

theorem proj_apply (v : V) : t.proj v = t.inv (f v) := rfl

theorem proj_mul (v : V) : s.proj (t.proj v) = s.proj v := by
  rw [proj_apply, proj_apply, t.right, proj_apply]

theorem proj_self (x : P) : t.proj x = x := congrArg Subtype.val (t.left x)

/-- The array for the point P in the chart based on H. -/
def values : Dual L V →ₗ[L] H →ₗ[L] L where
  toFun φ := (φ.comp t.proj).domRestrict H
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

variable (b : Basis I L (Dual L V)) (c : Basis J L H)
    (U : τ → Submodule L V) (r : τ → ℕ) [FiniteDimensional L V]

theorem values_relations (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i) :
    Relations s.proj U r (t.values (H := H)) := by
  constructor
  · intro φ x
    change φ (s.proj (t.proj x)) = φ x
    rw [proj_mul, proj_self]
  intro i φ hφ x
  exact constant_minor_eq_zero (x := fun j => t.proj (x j)) (Nat.lt_succ_of_le (hr i))
    hφ (fun _ => Subtype.property _)

def atPlane (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i) :
    RingOf b c s.proj U r →ₐ[L] L :=
  descend b c s.proj U r (s.values_relations t U r hr)

theorem atPlane_apply (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i)
    (φ : Dual L V) (x : H) :
    s.atPlane t b c U r hr (universal b c s.proj U r φ x) = φ (t.proj x) :=
  descend_apply b c s.proj U r (s.values_relations t U r hr) φ x

/-- Changing the plane used as column coordinates preserves the normalized
chart and its image. -/
def recentered (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i) :
    PlaneChart (s.atPlane t b c U r hr) P where
  entry := {
    toFun := fun φ => (universal b c s.proj U r φ).comp (s.inv.toLinearMap.comp (f.domRestrict P))
    map_add' := fun _ _ => LinearMap.ext fun _ => by simp
    map_smul' := fun _ _ => LinearMap.ext fun _ => by simp
  }
  residue := by
    intro φ x
    change s.atPlane t b c U r hr (universal b c s.proj U r φ (s.inv (f x))) = φ x
    rw [atPlane_apply, proj_apply, s.right, t.left]
  projection := t.proj
  retraction := fun x hx => t.proj_self ⟨x,hx⟩
  normalized := by
    intro φ x
    change universal b c s.proj U r (φ.comp t.proj) (s.inv (f x)) = _
    have heq : (φ.comp t.proj).comp s.proj = φ.comp t.proj := by
      ext v
      simp only [LinearMap.comp_apply, proj_mul]
    rw [← heq, (universal_relations b c s.proj U r).1, LinearMap.comp_apply,
      proj_apply, s.right, t.left]
  generates := by
    have hg := specialized_generate b c (Ideal.Quotient.mkₐ L (ideal b c s.proj U r))
      (Ideal.Quotient.mkₐ_surjective _ _)
    apply top_unique
    rw [← hg]
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨φ,x⟩,rfl⟩
    refine ⟨(φ,t.inv (f x)), ?_⟩
    change universal b c s.proj U r φ (s.inv (f (t.inv (f x)))) =
      universal b c s.proj U r φ x
    rw [t.right, s.left]

theorem recentered_rank (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i) (i : τ) :
    (s.recentered t b c U r hr).RankLE (U i) (r i) := by
  intro φ hφ x
  exact (universal_relations b c s.proj U r).2 i φ hφ (fun j => s.inv (f (x j)))

theorem atPlane_le (q : SectionAt f Q) (hr : ∀ i, finrank L (P.map (U i).mkQ) ≤ r i)
    (hs : ∀ i, finrank L (Q.map (U i).mkQ) ≤ r i)
    (he : s.atPlane t b c U r hr = s.atPlane q b c U r hs) : P ≤ Q := by
  intro v hv
  have h : v = q.proj v := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff L _).mp
    intro φ
    have hh := DFunLike.congr_fun he (universal b c s.proj U r φ (s.inv (f v)))
    rw [atPlane_apply, atPlane_apply, proj_apply t, proj_apply q, s.right,
      show t.inv (f v) = (⟨v,hv⟩ : P) from t.left ⟨v,hv⟩] at hh
    rw [map_sub]
    exact sub_eq_zero.mpr hh
  rw [h]
  exact Subtype.property (q.inv (f v))

end SectionAt
end ThreePlane.Affine
