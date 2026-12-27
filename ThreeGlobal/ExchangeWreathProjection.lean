module

public import ThreeGlobal.ExchangeWreathTransverse

/-!
# Projecting a transverse partition

The projected partition is again minimal with at least three points in
each part. It refines the old synchronization partition.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {R : Setoid Ω} {B : Setoid I} {j : ℕ}

/-- The three-point argument rules out complement twists. -/
theorem Exact.aligned_of_large [Fintype Λ] {d : Ω ≃ I × Subsets Λ j}
    (stage : Exact π q (subsetAction Λ j) d B) (b : Invariant q B)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (inv : Invariant π R) (minimal : Minimal π R) (large : Large R) (nle : ¬R ≤ fibers d) :
    R ≤ aligned d B := by
  classical
  have := subset_nontrivial lo hi
  have ha := stage.transport.aligned_invariant b
  have pair {i k : I} {x y : Subsets Λ j} (r : R.r (d.symm (i,x)) (d.symm (k,y)))
      (eq : x = y) : (aligned d B).r (d.symm (i,x)) (d.symm (k,y)) :=
    aligned_pair.mpr ⟨stage.transverse_class subset_transitive inv minimal nle r,eq⟩
  intro u v rel
  obtain ⟨⟨i,x⟩,rfl⟩ := d.symm.surjective u
  obtain ⟨a,c,ra,rc,xa,xc,ac⟩ := large (d.symm (i,x))
  obtain ⟨⟨k,y⟩,rfl⟩ := d.symm.surjective a
  obtain ⟨⟨l,z⟩,rfl⟩ := d.symm.surjective c
  by_cases xy : x = y
  · exact minimal _ ha _ _ ra (pair ra xy) xa rel
  by_cases xz : x = z
  · exact minimal _ ha _ _ rc (pair rc xz) xc rel
  have eq : y = z := Subtype.ext
    ((fixed_complement hi xy (stage.transverse_fix inv minimal nle ra)).symm.trans
      (fixed_complement hi xz (stage.transverse_fix inv minimal nle rc)))
  have r := R.trans (R.symm ra) rc
  exact minimal _ ha _ _ r (pair r eq) ac rel

/-- The old partition is a product of a partition of indices and singletons. -/
def ProductParts (R : Setoid Ω) (e : Ω ≃ I × Y) (L : Setoid I) : Prop :=
  ∀ i k x y, R.r (e.symm (i,x)) (e.symm (k,y)) ↔ L.r i k ∧ x = y

theorem Exact.product_parts (stage : Exact π q α e B)
    (moves : ∀ x y, ∃ p, α p x = y) (inv : Invariant π R)
    (le : R ≤ aligned e B) (a : Y) :
    ProductParts R e (R.comap fun i => e.symm (i,a)) := by
  intro i k x y
  have agree : R.r (e.symm (i,x)) (e.symm (k,x)) ↔ R.r (e.symm (i,a)) (e.symm (k,a)) := by
    obtain ⟨p,rfl⟩ := moves a x
    obtain ⟨g,hg⟩ := stage.vertical (fun _ => p) (fun _ _ _ => rfl)
    simpa only [hg] using inv g (e.symm (i,a)) (e.symm (k,a))
  constructor
  · intro r
    have eq := (aligned_pair.mp (le r)).2
    exact ⟨agree.mp (by rwa [← eq] at r),eq⟩
  rintro ⟨r,rfl⟩
  exact agree.mpr r

variable {L : Setoid I}

theorem ProductParts.large [Nonempty Y] (parts : ProductParts R e L) (large : Large R) : Large L := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  intro i
  obtain ⟨a,b,ra,rb,xa,xb,ab⟩ := large (e.symm (i,x))
  obtain ⟨⟨j,y⟩,rfl⟩ := e.symm.surjective a
  obtain ⟨⟨k,z⟩,rfl⟩ := e.symm.surjective b
  obtain ⟨ij,rfl⟩ := (parts _ _ _ _).mp ra
  obtain ⟨ik,rfl⟩ := (parts _ _ _ _).mp rb
  exact ⟨j,k,ij,ik,fun h => xa (by rw [h]),fun h => xb (by rw [h]),fun h => ab (by rw [h])⟩

theorem ProductParts.minimal [Nonempty Y] (parts : ProductParts R e L)
    (pr : Projects π q (fun x => (e x).1)) (minimal : Minimal π R) : Minimal q L := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  intro T ht i k r t ne u v rel
  have lift {i k : I} : T.r i k ↔
      (T.comap fun a => (e a).1).r (e.symm (i,x)) (e.symm (k,x)) := by
    change T.r i k ↔ T.r (e _).1 (e _).1
    rw [e.apply_symm_apply,e.apply_symm_apply]
  exact lift.mpr (minimal _ (pr.pull ht) _ _ ((parts i k x x).mpr ⟨r,rfl⟩)
    (lift.mp t) (fun eq => ne (Prod.mk.inj (e.symm.injective eq)).1)
    ((parts u v x x).mpr ⟨rel,rfl⟩))

theorem ProductParts.refine [Nonempty Y] (parts : ProductParts R e L)
    (le : R ≤ aligned e B) : L ≤ B := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact fun i k r => (aligned_pair.mp (le ((parts i k x x).mpr ⟨r,rfl⟩))).1

end ThreePlane.Exchange.Wreath

