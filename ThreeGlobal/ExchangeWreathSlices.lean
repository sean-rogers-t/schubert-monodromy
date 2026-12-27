module

public import ThreeGlobal.ExchangeWreathChainBase

/-!
# Restrictions of invariant equivalences to slices of a product

Horizontal lifts preserve the second coordinate. Constant vertical
permutations act on every fiber. A fully independent action also permits a
permutation in one fiber that fixes every point in the other fibers.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q I Ω Λ Y : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I} {α : Perm Λ →* Perm Y}
  {e : Ω ≃ I × Y} {B : Setoid I} {R T : Setoid Ω}

theorem At.apply {g : G} {i j : I} {p : Perm Λ}
    (h : At π α e g i j p) (x : Y) :
    π g (e.symm (i,x)) = e.symm (j,α p x) := e.eq_symm_apply.mpr (h x)

theorem Exact.horizontal (stage : Exact π q α e B) (δ : Q) :
    ∃ g, ∀ i x, π g (e.symm (i,x)) = e.symm (q δ i,x) := by
  obtain ⟨g,hg⟩ := stage.backward δ (fun _ => 1) (fun _ _ _ => rfl)
  exact ⟨g,fun i x => by simpa only [map_one,Perm.one_apply] using (hg i).apply x⟩

theorem Exact.vertical (stage : Exact π q α e B) (σ : I → Perm Λ) (hc : Constant B σ) :
    ∃ g, ∀ i x, π g (e.symm (i,x)) = e.symm (i,α (σ i) x) := by
  obtain ⟨g,hg⟩ := stage.backward 1 σ hc
  exact ⟨g,fun i x => by simpa only [map_one,Perm.one_apply] using (hg i).apply x⟩

theorem Exact.restrict_base (stage : Exact π q α e B) (inv : Invariant π R) (x : Y) :
    Invariant q (R.comap fun i => e.symm (i,x)) := by
  intro δ i j
  obtain ⟨g,hg⟩ := stage.horizontal δ
  simpa only [hg] using! inv g (e.symm (i,x)) (e.symm (j,x))

theorem Exact.restrict_fiber (stage : Exact π q α e B) (inv : Invariant π R) (i : I) :
    Invariant α (R.comap fun x => e.symm (i,x)) := by
  intro p x y
  obtain ⟨g,hg⟩ := stage.vertical (fun _ => p) (fun _ _ _ => rfl)
  simpa only [hg] using! inv g (e.symm (i,x)) (e.symm (i,y))

theorem Exact.fiber_iff (stage : Exact π q α e B) (trans : ∀ i j, ∃ δ, q δ i = j)
    (inv : Invariant π R) (i j : I) (x y : Y) :
    R.r (e.symm (i,x)) (e.symm (i,y)) ↔ R.r (e.symm (j,x)) (e.symm (j,y)) := by
  obtain ⟨δ,rfl⟩ := trans i j
  obtain ⟨g,hg⟩ := stage.horizontal δ
  simpa only [hg] using (inv g (e.symm (i,x)) (e.symm (i,y))).symm

theorem Exact.isolate (stage : Exact π q α e B) (i : I) (p : Perm Λ) :
    ∃ g, (∀ x, π g (e.symm (i,x)) = e.symm (i,α p x)) ∧
      ∀ j, ¬B.r i j → ∀ x, π g (e.symm (j,x)) = e.symm (j,x) := by
  classical
  let σ (j : I) := if B.r i j then p else 1
  have h : Constant B σ := by
    intro j k jk
    have eq : B.r i j ↔ B.r i k :=
      ⟨fun t => B.trans t jk,fun t => B.trans t (B.symm jk)⟩
    simp only [σ,eq]
  obtain ⟨g,hg⟩ := stage.vertical σ h
  exact ⟨g,fun x => by rw [hg,show σ i = p from ite_eq_left (B.refl _)],
    fun j hj x => by rw [hg,show σ j = 1 from ite_eq_right hj,map_one,Perm.one_apply]⟩

/-- An equivalence crossing synchronization classes contains entire fibers. -/
theorem Exact.crossing (stage : Exact π q α e B) (trans : ∀ i j, ∃ δ, q δ i = j)
    (moves : ∀ x y, ∃ p, α p x = y) (inv : Invariant π R)
    {i j : I} {a b : Y} (ij : ¬B.r i j) (rel : R.r (e.symm (i,a)) (e.symm (j,b)))
    (k : I) (x y : Y) : R.r (e.symm (k,x)) (e.symm (k,y)) := by
  have aux (z : Y) : R.r (e.symm (i,z)) (e.symm (j,b)) := by
    obtain ⟨p,rfl⟩ := moves a z
    obtain ⟨g,hg,fix⟩ := stage.isolate i p
    have r := (inv g _ _).mpr rel
    rw [hg,fix j ij] at r
    exact r
  exact (stage.fiber_iff trans inv i k x y).mp (R.trans (aux x) (R.symm (aux y)))

end ThreePlane.Exchange.Wreath

