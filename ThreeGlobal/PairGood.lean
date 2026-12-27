module

public import ThreeBridge.Packed

/-!
# Split subspaces along an arm

All dimension bounds are split matrix conditions over the test ring.
Extension means the span of the images, also over nonflat maps.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {t u h : ℕ}

def Good (h : ℕ) (W : Submodule A (Fin t → A)) : Prop :=
  ∃ (X : Matrix (Fin t) (Fin h) A) (D : Matrix (Fin h) (Fin t) A),
    D * X = 1 ∧ X.mulVecLin.range = W

def extend (f : A →+* B) (W : Submodule A (Fin t → A)) : Submodule B (Fin t → B) :=
  Submodule.span B ((fun v : Fin t → A => f ∘ v) '' (W : Set _))

def Carries (M : Matrix (Fin u) (Fin t) A)
    (W : Submodule A (Fin t → A)) (Z : Submodule A (Fin u → A)) : Prop :=
  ∀ x ∈ W, M *ᵥ x ∈ Z

theorem extend_range (f : A →+* B) (X : Matrix (Fin t) (Fin h) A) :
    extend f X.mulVecLin.range = (X.map f).mulVecLin.range := by
  unfold extend
  symm
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨X.col j, ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨f ∘ x, funext fun i => (RingHom.map_mulVec f X x i).symm⟩

theorem Good.extend {W : Submodule A (Fin t → A)} (hw : Good h W) (f : A →+* B) :
    Good h (extend f W) := by
  obtain ⟨X,D,hd,rfl⟩ := hw
  refine ⟨_, D.map f, ?_, (extend_range f X).symm⟩
  rw [← Matrix.map_mul, hd, Matrix.map_one] <;> simp

theorem Carries.extend {M : Matrix (Fin u) (Fin t) A}
    {W : Submodule A (Fin t → A)} {Z : Submodule A (Fin u → A)}
    (hm : Carries M W Z) (f : A →+* B) :
    Carries (M.map f) (extend f W) (extend f Z) := by
  change Pair.extend f W ≤ (Pair.extend f Z).comap (M.map f).mulVecLin
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.subset_span ⟨M *ᵥ x,hm x hx,funext (RingHom.map_mulVec f M x)⟩

theorem extend_id (W : Submodule A (Fin t → A)) : extend (RingHom.id A) W = W := by
  change Submodule.span A (id '' (W : Set _)) = W
  rw [Set.image_id, Submodule.span_eq]

theorem extend_comp (g : B →+* C) (f : A →+* B) (W : Submodule A (Fin t → A)) :
    extend (g.comp f) W = extend g (extend f W) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨f ∘ x, Submodule.subset_span ⟨x,hx,rfl⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change g ∘ x ∈ extend (g.comp f) W
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x,hx,rfl⟩ := hy
      exact Submodule.subset_span ⟨x,hx,rfl⟩
    | zero => rw [show g ∘ (0 : Fin t → B) = 0 from funext fun _ => map_zero g]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show g ∘ (x + y) = g ∘ x + g ∘ y from funext fun i => map_add g _ _]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [show g ∘ (c • x) = g c • (g ∘ x) from funext fun i => map_mul g _ _]
      exact Submodule.smul_mem _ _ hx

end ThreePlane.Pair
