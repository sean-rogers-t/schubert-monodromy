module

public import ThreePlane.SchubertFiber
public import ThreePlane.ChartFunctorPoints

/-!
Recover solution planes from *all* rational points of a single chart.
No bijection between the abstract fiber and a list of solutions is
assumed in the point-count calculation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Affine

open Module

variable {L V I J τ : Type*} [Field L] [AddCommGroup V] [Module L V]
  [FiniteDimensional L V] {H P : Submodule L V}

theorem rank_of_determinants {r : ℕ}
    (h : ∀ φ : Fin (r+1) → Dual L V, (∀ i, φ i ∈ P.dualAnnihilator) →
      ∀ u : Fin (r+1) → H, (Matrix.of fun i j => φ i (u j)).det = 0) :
    finrank L (H.map P.mkQ) ≤ r := by
  classical
  by_contra! hn
  obtain ⟨u, ψ, hu, hψ, hI⟩ := exists_minor_pivot H P rfl
  let f := Fin.castLE (show r+1 ≤ finrank L (H.map P.mkQ) from hn)
  have hinj : Function.Injective f := Fin.castLE_injective _
  have hx := h (fun i => ψ (f i)) (fun i => hψ (f i))
    (fun j => ⟨u (f j), hu (f j)⟩)
  have he : (Matrix.of fun i j => ψ (f i) (u (f j))) = 1 := by
    ext i j
    simp [hI, hinj.eq_iff, Matrix.one_apply]
  exact one_ne_zero ((Matrix.det_one (n := Fin (r+1)) (R := L)).symm.trans
    ((congrArg Matrix.det he.symm).trans hx))

variable (b : Basis I L (Dual L V)) (c : Basis J L H)
  (p : Retraction H) (U : τ → Submodule L V) (r : τ → ℕ)

/-- The variable family in the graph chart specializes to a section of
the projection, whose image is the recovered solution plane. -/
theorem point_columns (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (π : RingOf b c p.p U r →ₐ[L] L) :
    ∃ T : End L V, (∀ x : H, p.p (T x) = x) ∧
      ∀ φ x, π (universal b c p.p U r φ x) = φ (T x) := by
  obtain ⟨T,hT⟩ := (originChart b c p U r hr).realizes π.toLinearMap
  have ht : ∀ φ (x : H), π (universal b c p.p U r φ x) = φ (T x) := hT
  refine ⟨T, fun x => ?_, ht⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro φ
  have hq := ht (φ.comp p.p) x
  rw [(universal_relations b c p.p U r).1, π.commutes, LinearMap.comp_apply] at hq
  rw [map_sub]
  exact sub_eq_zero.mpr hq.symm

lemma plane_rank (π : RingOf b c p.p U r →ₐ[L] L)
    {T : End L V} (ht : ∀ φ (x : H), π (universal b c p.p U r φ x) = φ (T x)) :
    ∀ i, finrank L ((H.map T).map (U i).mkQ) ≤ r i := by
  intro i
  apply rank_of_determinants
  intro φ hφ x
  have hx (j) : ∃ u : H, T u = x j := by
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (x j).property
    exact ⟨⟨v,hv⟩,he⟩
  choose u hu using hx
  have hm := congrArg π ((universal_relations b c p.p U r).2 i φ hφ u)
  rw [AlgHom.map_det, map_zero] at hm
  convert hm using 2
  ext l j
  exact ((ht (φ l) (u j)).trans (congrArg (φ l) (hu j))).symm

def Retraction.toPlane (p : Retraction H) : V →ₗ[L] H :=
  p.p.codRestrict H p.lands

def Retraction.section (p : Retraction H) : SectionAt p.toPlane H :=
  ⟨LinearEquiv.refl _ _, fun x => Subtype.ext (p.fixes _ x.property)⟩

def toSection {T : End L V} (hT : ∀ x : H, p.p (T x) = x) :
    SectionAt p.toPlane (H.map T) := by
  let f : H →ₗ[L] H.map T :=
    (T.domRestrict H).codRestrict _ fun x => Submodule.mem_map.mpr ⟨x, x.property, rfl⟩
  have hs : ∀ x, p.toPlane (f x) = x := fun x => Subtype.ext (hT x)
  have hi : Function.Injective f := by
    intro x y he
    rw [← hs x, ← hs y, he]
  have hr : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x,hx⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hr⟩,hs⟩


theorem recover (hr : ∀ i, finrank L (H.map (U i).mkQ) ≤ r i)
    (π : RingOf b c p.p U r →ₐ[L] L) :
    ∃ P : Submodule L V, finrank L P = finrank L H ∧
      (∀ i, finrank L (P.map (U i).mkQ) ≤ r i) ∧
      (P = H → π = origin b c p U r hr) ∧
      ∃ B : PlaneChart π P, ∀ i, B.RankLE (U i) (r i) := by
  obtain ⟨T,hT,ht⟩ := point_columns b c p U r hr π
  let t := toSection p hT
  have hs := plane_rank b c p U r π ht
  refine ⟨H.map T, t.inv.finrank_eq.symm, hs, ?_, ?_⟩
  · intro he
    apply point_ext
    intro φ x
    have hm : T x ∈ H.map T := Submodule.mem_map.mpr ⟨x,x.property,rfl⟩
    have hx := hT x
    rw [he] at hm
    rw [p.fixes _ hm] at hx
    rw [ht φ x, hx]
    exact ((originChart b c p U r hr).residue φ x).symm
  have hπ : π = p.section.atPlane t b c U r hs := by
    apply point_ext
    intro φ x
    rw [ht φ x]
    change φ (T x) = p.section.atPlane t b c U r hs
      (universal b c p.section.proj U r φ x)
    rw [SectionAt.atPlane_apply, SectionAt.proj_apply]
    change φ (T x) = φ (T (p.p x))
    rw [p.fixes _ x.property]
  rw [hπ]
  exact ⟨p.section.recentered t b c U r hs, p.section.recentered_rank t b c U r hs⟩

end ThreePlane.Affine
