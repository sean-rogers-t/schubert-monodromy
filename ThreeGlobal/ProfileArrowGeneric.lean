module

public import ThreeGlobal.ProfileSpecialization
public import ThreeBridge.ActionCell

/-!
# Independence in the flag and arrow coordinate systems

These implications use the functorial frame chart over local rings. In
particular they do not assume that an arbitrary rational inverse preserves
algebraic independence at a possibly exceptional point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair MvPolynomial

variable {K L A ι : Type} [Field K] [Field L] [Algebra K L] [CommRing A] {n : ℕ}

theorem unpack_map (f : A →+* L) (x : Entry ι n → A) :
    (fun i => (unpack x i).map f) = unpack (f ∘ x) := by
  rw [← entries_unpack x] -- give the tuple a named matrix representative
  rw [unpack_entries, ← entries_map, unpack_entries]

theorem frames_of_independent {ar : ι → Arrows n L}
    (hi : AlgebraicIndependent K (entries ar)) :
    ∃ (x : ↥(strictIndices ι n) → L) (Z : Bases ι n L), ar = arms x Z ∧
      AlgebraicIndependent K x := by
  let y := cellVariables K ι n
  let Y : Bases ι n (CellField K ι n) := fun _ _ => 1
  obtain ⟨T, _, _, f, g, hf, _, t, ht, htg⟩ := specialize hi (entries (arms y Y))
  have eq : (fun i => (unpack t i).map g.toRingHom) = arms y Y := by
    rw [unpack_map, show g.toRingHom ∘ t = _ from htg, unpack_entries]
  have ho (i : ι) (j : Fin (n+1)) :
      IsUnit (leading j ((unpack t i).comp j)).det := by
    have hu := arms_open y Y i j
    rw [← eq] at hu
    change IsUnit (leading j (((unpack t i).map g.toRingHom).comp j)).det at hu
    rw [Arrows.comp_map] at hu
    apply (isUnit_map_iff g _).mp
    change IsUnit (g.toRingHom (leading j ((unpack t i).comp j)).det)
    rw [RingHom.map_det]
    exact hu
  obtain ⟨⟨x,Z⟩,hz⟩ := (allFrameEquiv ι n T).surjective (fun i => ⟨unpack t i, ho i⟩)
  have hc : arms x Z = unpack t := funext fun i => congrArg Subtype.val (congrFun hz i)
  have hg : g ∘ x = y := by
    apply (arms_injective (Z := Z.map g.toRingHom) (Z' := Y) (y := g.toRingHom ∘ x)
      (y' := y) ?_).1
    rw [arms_map, hc, eq]
  have hx : AlgebraicIndependent K x := AlgebraicIndependent.of_comp g
    (hg.symm ▸ cellVariables_independent K ι n)
  refine ⟨f.toRingHom ∘ x, Z.map f.toRingHom, ?_, hx.map (f := f) hf.injOn⟩
  rw [arms_map, hc, unpack_map, show f.toRingHom ∘ t = _ from ht, unpack_entries]

theorem independent_of_frames {x : ↥(strictIndices ι n) → L} {Z : Bases ι n L}
    (hi : AlgebraicIndependent K (Sum.elim Z.entries x)) :
    AlgebraicIndependent K (entries (arms x Z)) := by
  let E := FractionRing (MvPolynomial (Entry ι n) K)
  let u : Entry ι n → E := algebraMap (MvPolynomial (Entry ι n) K) E ∘ X
  have hu : AlgebraicIndependent K (entries (unpack u)) := by
    rw [entries_unpack]
    exact free_variables K _
  obtain ⟨y,Y,hy,_⟩ := frames_of_independent hu
  rw [hy] at hu
  obtain ⟨T, _, _, f, g, hf, _, t, ht, htg⟩ := specialize hi (Sum.elim Y.entries y)
  let w := t ∘ Sum.inl
  let v := t ∘ Sum.inr
  have hf₁ : f ∘ w = Z.entries := funext fun i => congrFun ht (Sum.inl i)
  have hf₂ : f.toRingHom ∘ v = x := funext fun i => congrFun ht (Sum.inr i)
  have hg₁ : g ∘ w = Y.entries := funext fun i => congrFun htg (Sum.inl i)
  have hg₂ : g.toRingHom ∘ v = y := funext fun i => congrFun htg (Sum.inr i)
  let W := BasisLifts.ofEntries g Y w hg₁
  have hw : W.val.map f.toRingHom = Z := Bases.entries_injective hf₁
  have h : AlgebraicIndependent K (entries (arms v W.val)) := by
    apply AlgebraicIndependent.of_comp g
    change AlgebraicIndependent K (g.toRingHom ∘ entries (arms v W.val))
    rw [← entries_map, ← arms_map, W.property, hg₂]
    exact hu
  have h' : AlgebraicIndependent K (f.toRingHom ∘ entries (arms v W.val)) :=
    h.map (f := f) hf.injOn
  rw [← entries_map, ← arms_map, hw, hf₂] at h'
  exact h'

end ThreePlane.Profile
