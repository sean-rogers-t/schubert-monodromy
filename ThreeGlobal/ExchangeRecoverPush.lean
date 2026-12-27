module

public import ThreeGlobal.ExchangeRecoverPairBottom

/-!
# Descent of pair equivalence to the common quotient
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Q P Ω Ψ I J : Type} [Group G] [Group H] [Group Q] [Group P]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I} {p : P →* Perm J}
  {f : Ω ≃ Ψ} {a : I ≃ J}

/-- To compare a pair of classes, lift one witnessing motion and
transfer the resulting ordered pair. No common lift of all motions
is needed. -/
theorem PairData.pushforward (data : PairData π ρ f) {u : Ω → I} {v : Ψ → J}
    (pr : Projects π q u) (other : Projects ρ p v) (onto : Function.Surjective u)
    (act : ∀ x, a (u x) = v (f x)) : PairData q p a := by
  intro i j k l
  obtain ⟨x,rfl⟩ := onto i
  obtain ⟨y,rfl⟩ := onto j
  constructor
  · rintro ⟨δ,rfl,rfl⟩
    obtain ⟨g,hg⟩ := pr.backward δ
    obtain ⟨h,hx,hy⟩ := (data x y (π g x) (π g y)).mp ⟨g,rfl,rfl⟩
    obtain ⟨γ,hγ⟩ := other.forward h
    exact ⟨γ,by rw [act,← hγ,hx,← act,hg],by rw [act,← hγ,hy,← act,hg]⟩
  rintro ⟨γ,hx,hy⟩
  obtain ⟨h,hh⟩ := other.backward γ
  obtain ⟨z,hz⟩ := f.surjective (ρ h (f x))
  obtain ⟨w,hw⟩ := f.surjective (ρ h (f y))
  obtain ⟨g,gx,gy⟩ := (data x y z w).mpr ⟨h,hz.symm,hw.symm⟩
  obtain ⟨δ,hδ⟩ := pr.forward g
  exact ⟨δ,a.injective (by rw [← hδ,gx,act,hz,hh,← act,hx]),
    a.injective (by rw [← hδ,gy,act,hw,hh,← act,hy])⟩

variable {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {j k : ℕ}
  {e : Ω ≃ I × Subsets Λ j} {d : Ψ ≃ J × Subsets Γ k}

theorem PairData.layer [Nonempty I] [Nonempty J] (data : PairData π ρ f)
    (s : Exact π q (subsetAction Λ j) e ⊥) (t : Exact ρ p (subsetAction Γ k) d ⊥)
    (trans : ∀ x y, ∃ δ, q δ x = y) (tr : ∀ x y, ∃ γ, p γ x = y)
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (low : 1 ≤ k) (high : 2*k ≤ Fintype.card Γ)
    (ok : (Fintype.card Λ,j) ≠ (4,2)) (ok' : (Fintype.card Γ,k) ≠ (4,2)) :
    (Fintype.card Λ,j) = (Fintype.card Γ,k) ∧ ∃ a, PairData q p a := by
  have := subset_nontrivial lo hi
  have := subset_nontrivial low high
  have first := s.pairBottom trans lo hi ok
  have second := t.pairBottom tr low high ok'
  have eq : fibers e = (fibers d).comap f := first.unique (data.bottom second)
  obtain ⟨x,_,_⟩ := first.twins
  have rank := data.pairRank (fibers d)
  have degree := classSize_comap f (fibers d) x
  rw [← eq,t.pairRank_fibers tr high] at rank
  rw [← eq,classSize_fibers d] at degree
  obtain ⟨r,m⟩ := s.recover_bottom trans lo hi (s.bottom trans lo hi) x rank degree
  obtain ⟨a,act⟩ := equiv_of_fibers (show fibers e = fibers (f.trans d) from eq)
  exact ⟨Prod.ext m.symm r.symm, a,
    data.pushforward s.transport.projects t.transport.projects (first_surjective e) act⟩

end ThreePlane.Exchange.Wreath
