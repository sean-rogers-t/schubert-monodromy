module

public import Schubert.GlobalIntersection
public import Schubert.EqualityIdeal

@[expose] public section

/-! # Grassmannian points on principal opens

Vectors and vanishing relations have a common denominator because the
ambient coordinates are finite. A projector onto a complement turns
membership in a plane into vanishing in the free ambient module.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent Global

variable {R S α β : Type*} [CommRing R] [CommRing S]
  [Fintype α] [Fintype β] {n : ℕ}

theorem common_pow {I : Type*} [Finite I] (p : I → ℕ → Prop)
    (h : ∀ i, ∃ n, p i n) (step : ∀ i n k, p i n → p i (k + n)) :
    ∃ N, ∀ i, p i N := by
  choose e he using h
  obtain ⟨N,hN⟩ := (Set.finite_range e).bddAbove
  refine ⟨N,fun i => ?_⟩
  simpa only [Nat.sub_add_cancel (hN (Set.mem_range_self i))] using
    step i (e i) (N - e i) (he i)

omit [Fintype α] [Fintype β] in
theorem smul_image (φ : R →+* S) (a : R) (x : (α → R) × (β → R)) :
    mapAmbient φ (a • x) = φ a • mapAmbient φ x :=
  Prod.ext (funext fun _ => map_mul φ _ _) (funext fun _ => map_mul φ _ _)

section
variable (f : R) [Algebra R S] [IsLocalization.Away f S]

include f in
private theorem clear_fn {I : Type*} [Finite I] (x : I → S) :
    ∃ N, ∀ i, ∃ a : R, algebraMap R S a = algebraMap R S f ^ N * x i := by
  apply common_pow (fun i n => ∃ a : R, algebraMap R S a = algebraMap R S f ^ n * x i)
  · intro i
    obtain ⟨k,v,h⟩ := IsLocalization.Away.surj f (x i)
    exact ⟨k,v,h.symm.trans (mul_comm _ _)⟩
  · rintro i n k ⟨a,h⟩
    exact ⟨f ^ k * a,by rw [map_mul,map_pow,h,pow_add,mul_assoc]⟩

include f in
theorem clear_vector (x : (α → S) × (β → S)) :
    ∃ N, ∃ v : (α → R) × (β → R), mapAmbient (algebraMap R S) v =
      algebraMap R S f ^ N • x := by
  obtain ⟨N,h⟩ := clear_fn f (Sum.elim x.1 x.2)
  choose a ha using h
  exact ⟨N,(a ∘ Sum.inl,a ∘ Sum.inr),
    Prod.ext (funext fun i => ha (.inl i)) (funext fun i => ha (.inr i))⟩

include f in
theorem clear_zero (x : (α → R) × (β → R))
    (h : mapAmbient (algebraMap R S) x = 0) : ∃ N, f ^ N • x = 0 := by
  let c := Sum.elim x.1 x.2
  have hc (i) : algebraMap R S (c i) = algebraMap R S 0 := by
    rw [map_zero]
    cases i with
    | inl i => exact congrArg (fun v => v.1 i) h
    | inr j => exact congrArg (fun v => v.2 j) h
  obtain ⟨N,hN⟩ := common_pow (fun i n => f ^ n * c i = 0)
    (fun i => by simpa using IsLocalization.Away.exists_of_eq f (hc i))
    (fun i n k he => by rw [pow_add,mul_assoc,he,mul_zero])
  exact ⟨N,Prod.ext (funext fun i => hN (.inl i)) (funext fun i => hN (.inr i))⟩

include f in
/-- If a vector belongs to a plane after inverting f, a power of f times
that vector belongs to the original plane. -/
theorem clear_member (P : Plane R α β n) (v : (α → R) × (β → R))
    (h : mapAmbient (algebraMap R S) v ∈
      (mapPlane (algebraMap R S) P).toSubmodule) : ∃ N, f ^ N • v ∈ P.toSubmodule := by
  rw [← ker_mapEnd_residualProj,LinearMap.mem_ker,mapEnd_apply] at h
  obtain ⟨N,hN⟩ := clear_zero f _ h
  exact ⟨N,by rw [← ker_residualProj,LinearMap.mem_ker,map_smul,hN]⟩

end

variable {J : Type*} (f : J → R) (span : Ideal.span (Set.range f) = ⊤)
include span

private theorem local_joint {x : R}
    (h : ∀ j, algebraMap R (Localization.Away (f j)) x = 0) : x = 0 := by
  let I := Module.eqIdeal R x 0
  suffices I = ⊤ by simpa [I,Module.eqIdeal] using (Ideal.eq_top_iff_one I).mp this
  by_contra bad
  obtain ⟨_,⟨j,rfl⟩,disj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top _ span I bad
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (f j) ((h j).trans (map_zero _).symm)
  exact Set.disjoint_left.mp disj (show f j ^ k ∈ I from hk) ⟨k,rfl⟩

/-- Equality on a principal open cover reflects equality without a
finiteness hypothesis on the indexing set. -/
theorem plane_ext_cover {P Q : Plane R α β n}
    (h : ∀ j, mapPlane (algebraMap R (Localization.Away (f j))) P =
      mapPlane (algebraMap R (Localization.Away (f j))) Q) : P = Q := by
  rw [← mapPlane_id P,← mapPlane_id Q,← planeEqualityIdeal_iff]
  intro x hx
  exact local_joint f span fun j => (planeEqualityIdeal_iff P Q _).mpr (h j) hx

end Schubert.Atlas
