module

public import ThreeGlobal.ExchangeClosureOrbits

/-!
# Preserving triples with three matching pair orbits

The hypothesis concerns only triples whose three ordered pairs
lie in one orbit. It passes to the base and forces the local
orientation needed to recognize permutations of letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ Y : Type} [Group G] [Group Q] {π : G →* Perm Ω} {q : Q →* Perm I}
  {α : Perm Λ →* Perm Y} {σ : Perm Ω} {δ : Perm I}

/-- Equilateral with respect to ordered-pair orbits. -/
def Triangles (π : G →* Perm Ω) (σ : Perm Ω) : Prop :=
  ∀ x y v, PairOrbit π x y x v → PairOrbit π x y y v →
    ∃ g, π g x = σ x ∧ π g y = σ y ∧ π g v = σ v

theorem Exact.pair_lift {e : Ω ≃ I × Y} (s : Exact π q α e ⊥)
    (y : Y) {i k u v : I} (h : PairOrbit q i k u v) :
    PairOrbit π (e.symm (i,y)) (e.symm (k,y)) (e.symm (u,y)) (e.symm (v,y)) := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨l,hl⟩ := s.backward g (fun _ => 1) (constant_bot _)
  exact ⟨l,e.injective (by rw [hl i,map_one,Perm.one_apply,e.apply_symm_apply]),
    e.injective (by rw [hl k,map_one,Perm.one_apply,e.apply_symm_apply])⟩

theorem Triangles.descend [Nonempty Y] {e : Ω ≃ I × Y} (h : Triangles π σ)
    (s : Exact π q α e ⊥) (proj : ∀ x, (e (σ x)).1 = δ (e x).1) : Triangles q δ := by
  intro i k u a b
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g,gi,gk,gu⟩ := h _ _ _ (s.pair_lift y a) (s.pair_lift y b)
  obtain ⟨r,p,_,hg⟩ := s.forward g
  have send {v : I} (hv : π g (e.symm (v,y)) = σ (e.symm (v,y))) : q r v = δ v := by
    have eq := proj (e.symm (v,y))
    rw [← hv,hg v,e.apply_symm_apply] at eq
    exact eq
  exact ⟨r,send gi,send gk,send gu⟩

variable [Fintype Λ] {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

theorem Triangles.aligned (h : Triangles π σ) (s : Exact π q (subsetAction Λ j) e ⊥)
    (base : ∀ i k, ∃ r, q r i = k)
    (two : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ) (i : I)
    (F : Perm (Subsets Λ j))
    (hf : ∀ x, e (σ (e.symm (i,x))) = (δ i,F x)) : Johnson.Oriented F := by
  obtain ⟨a,b,c,ne,ab,ac,bc,row,_⟩ := Johnson.row_pair two hi
  have orbit (x y : Subsets Λ j) (eq : Johnson.dist x y = 1) :
      PairOrbit π (e.symm (i,a)) (e.symm (i,b)) (e.symm (i,x)) (e.symm (i,y)) := by
    apply (s.exchange_iff base (by rw [e.apply_symm_apply,e.apply_symm_apply])
      (by rw [e.apply_symm_apply,e.apply_symm_apply])).mpr
    simp only [e.apply_symm_apply]
    exact ab.trans eq.symm
  obtain ⟨g,ga,gb,gc⟩ := h _ _ _ (orbit a c ac) (orbit b c bc)
  obtain ⟨_,p,_,hg⟩ := s.forward g
  have letter {x} (eq : π g (e.symm (i,x)) = σ (e.symm (i,x))) :
      F x = subsetAction Λ j (p i) x := by
    have move := hg i x
    rw [eq,hf] at move
    exact (Prod.mk.inj move).2
  refine ⟨a,b,c,ne,ab,ac,.inl ⟨row,?_⟩⟩
  rw [letter ga,letter gb,letter gc,Johnson.action_common]
  exact row

omit [Fintype Λ] in
theorem pair_local (h : σ ∈ pairClosure π)
    (s : Exact π q (subsetAction Λ j) e ⊥) (i : I)
    (F : Perm (Subsets Λ j))
    (hf : ∀ x, e (σ (e.symm (i,x))) = (δ i,F x)) : Johnson.Preserves F := by
  intro x y
  obtain ⟨g,hx,hy⟩ := h (e.symm (i,x)) (e.symm (i,y))
  obtain ⟨_,p,_,hg⟩ := s.forward g
  have ex := hg i x
  have ey := hg i y
  rw [hx,hf] at ex
  rw [hy,hf] at ey
  rw [(Prod.mk.inj ex).2,(Prod.mk.inj ey).2]
  exact Johnson.action_dist _ _ _

end ThreePlane.Exchange.Wreath
