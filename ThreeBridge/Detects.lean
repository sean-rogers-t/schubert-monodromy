module

public import ThreeBridge.Recover

/-!
A simultaneous specialization of the universal sparse frame gives the
whole stalk at every point of the incidence lying over the divisor.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open Matrix MvPolynomial Schubert.Descent IsLocalRing AlgebraicGeometry CategoryTheory
open ThreePlane.Trait Cover

variable {D A K L ι : Type} [CommRing D] [CommRing A] [Field K] [Field L]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

namespace Big


variable {p : Ideal (CellRing K ι n)} {j : Pol K ι n k →+* D} {hk : k ≤ n}

def Detects (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (p : Ideal (CellRing K ι n))
    (j : Pol K ι n k →+* D) : Prop :=
  ∀ d : D, (∀ (A : Type) [CommRing A] (f : D →+* A),
        Test hk a m p A (f.comp j) → IsUnit (f d)) → IsUnit d

theorem Detects.matrix (h : Detects hk a m p j) {r : ℕ} (M : Matrix (Fin r) (Fin r) D)
    (hu : ∀ (A : Type) [CommRing A] (f : D →+* A), Test hk a m p A (f.comp j) →
      IsUnit (f.mapMatrix M)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply h
  intro A _ f ht
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (hu A f ht)

theorem Detects.t (h : Detects hk a m p j) : IsUnit (T j) :=
  h.matrix _ fun _ _ _ he => he.1

theorem Detects.b (h : Detects hk a m p j) (i : ι) : IsUnit (B j i) :=
  h.matrix _ fun _ _ _ he => he.2.1 i

theorem Detects.s (h : Detects hk a m p j) (i : ι) : IsUnit (S a m j i) := by
  apply h.matrix
  intro A _ f he
  rw [S_map]
  exact he.2.2.1 i

theorem Detects.z (h : Detects hk a m p j) (i : ι) : IsUnit (Z hk a m j i) := by
  apply h.matrix
  intro A _ f he
  obtain ⟨v,_,hv,_⟩ := he.2.2.2
  rw [Z_map hk a m j f i (h.s i), hv, Matrix.isUnit_iff_isUnit_det, cellMatrix_det]
  exact isUnit_one


theorem Detects.cell (h : Detects hk a m p j) :
    ∃ u : CellRing K ι n →+* D, (∀ c : K, u (C c) = j (C c)) ∧
      (∀ i, ((cellMatrix (u ∘ cellParameters K ι n) i).adjugate *
        Z hk a m j i).IsUpperTriangular) ∧
      (∀ (A : Type) [CommRing A] (f : D →+* A), Test hk a m p A (f.comp j) →
        ∀ i, cellMatrix ((f.comp u) ∘ cellParameters K ι n) i = Z hk a m (f.comp j) i) := by
  have aux (i : ι) (d : D) (ht : ∀ (A : Type) [CommRing A] (f : D →+* A),
      (f.mapMatrix (Z hk a m j i)).IsLowerTriangular →
      (∀ r, (f.mapMatrix (Z hk a m j i)) r r = 1) → IsUnit (f d)) : IsUnit d := by
    apply h
    intro A _ f hv
    obtain ⟨hl,hd⟩ := specializing i (h.s i) f hv
    exact ht A f hl hd
  choose l hl hd hu he using fun i => exists_lower (Z hk a m j i) (h.z i) (aux i)
  obtain ⟨u,hc,hm⟩ := mkCell j l hl hd
  refine ⟨u,hc,fun i => by rw [hm]; exact hu i,?_⟩
  intro A _ f ht i
  obtain ⟨hl', hd'⟩ := specializing i (h.s i) f ht
  change cellMatrix (f ∘ (u ∘ cellParameters K ι n)) i = _
  rw [← cellMatrix_map, hm, he i A f hl' hd', Z_map hk _ _ _ _ i (h.s i)]

theorem Detects.base (h : Detects hk a m p j) :
    ∃ u : CellRing K ι n →+* D, (∀ t, t ∉ p → IsUnit (u t)) ∧
      AdaptedTo (u ∘ cellParameters K ι n) a m (frontCols hk (T j)) ∧
      (∀ (A : Type) [CommRing A] (f : D →+* A), Test hk a m p A (f.comp j) →
        ∀ v : CellRing K ι n →+* A, (∀ c : K, (f.comp j) (C c) = v (C c)) →
        (∀ i, Z hk a m (f.comp j) i = cellMatrix (v ∘ cellParameters K ι n) i) →
        f.comp u = v) := by
  obtain ⟨u,hc,hu,hv⟩ := h.cell

  have eqn (A : Type) [CommRing A] (f : D →+* A) (ht : Test hk a m p A (f.comp j))
      (v : CellRing K ι n →+* A) (hc' : ∀ c : K, (f.comp j) (C c) = v (C c))
      (he : ∀ i, Z hk a m (f.comp j) i = cellMatrix (v ∘ cellParameters K ι n) i) :
      f.comp u = v := by
    apply cell_ext
    · intro c
      exact (congrArg f (hc c)).trans (hc' c)
    · exact fun i => (hv A f ht i).trans (he i)
  refine ⟨u,?_,?_,eqn⟩
  · intro t htp
    apply h
    intro A _ f ht
    obtain ⟨v,hc',he,hf⟩ := ht.2.2.2
    change IsUnit ((f.comp u) t)
    rw [eqn A f ht v hc' he]
    exact hf _ htp
  · intro i
    refine ⟨B j i,h.b i,?_⟩
    rw [Matrix.mul_assoc, ← recover hk a m j i (h.s i), ← Matrix.mul_assoc]
    exact upper_sparse (hu i) (sparse hk _ _ _ i)

end Big
end ThreePlane.Bridge
