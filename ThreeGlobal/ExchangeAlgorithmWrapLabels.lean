module

public import ThreeGlobal.RealizeAll
public import ThreeGlobal.ExchangeRecoverCompose
public import ThreeGlobal.ExchangeClassifier

/-!
# Relabeling flags and appending an outer layer

The construction of a four-rectangle extension uses a disjoint sum of
label types. Input lists use finite ordinals. We compare the actions by
realizing the two systems on the same independent square matrices,
with exactly the same group fixing the matrices.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open Wreath Realize Letters ThreePlane.Compute

variable {K ι κ : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Fintype ι] [Fintype κ] {k m n : ℕ} {a : ι → Fin k → ℕ} {b : κ → Fin k → ℕ}
  {xs : List (ℕ × ℕ)}

theorem relabel (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (s : Shape a n m) (s' : Shape b n m) (e : ι ≃ κ) (same : ∀ i, b (e i) = a i) :
    ∃ f, SameAction (geometricAction K n m a) (geometricAction K n m b) f := by
  obtain ⟨L,_,_,_,y,hy⟩ := independent_constants K (Realize.Entry κ (Fin n) n)
  let p : Realize.Entry ι (Fin n) n ≃ Realize.Entry κ (Fin n) n :=
    e.prodCongr (Equiv.refl _)
  obtain ⟨g,u,ag⟩ := array_action s (hy.comp p p.injective)
  obtain ⟨h,v,ah⟩ := array_action s' hy
  have flags (i : ι) (j : Fin k) : steps g a m i j = steps h b m (e i) j := by
    have le : prescribedPivots m (a i) j ≤ n := by
      have := s.size
      unfold prescribedPivots
      omega
    rw [steps,steps,same,ag.flags _ _ le,ah.flags _ _ le]
    rfl
  have sameSol (H : Submodule L (Fin n → L)) :
      H ∈ solutions g a m ↔ H ∈ solutions h b m := by
    constructor
    · rintro ⟨dim,hg⟩
      refine ⟨dim,fun i j => ?_⟩
      obtain ⟨t,rfl⟩ := e.surjective i
      rw [← flags t j]
      exact hg t j
    rintro ⟨dim,hh⟩
    exact ⟨dim,fun i j => by rw [flags]; exact hh (e i) j⟩
  let c : ↥(solutions g a m) ≃ ↥(solutions h b m) := Equiv.subtypeEquivRight sameSol
  let f := (u.trans c).trans v.symm
  have cf (P) : (v (f P)).val = (u P).val := by
    change (v (v.symm (c (u P)))).val = _
    rw [v.apply_symm_apply]
    rfl
  refine ⟨f,?_,?_⟩
  · intro σ
    obtain ⟨τ,fix,act⟩ := ag.lift σ
    have ht : Fixes τ y := by
      intro i
      obtain ⟨i,rfl⟩ := p.surjective i
      exact fix i
    obtain ⟨ρ,move⟩ := ah.descend τ ht
    refine ⟨ρ,fun P => v.injective (Subtype.ext ?_)⟩
    rw [cf,act,move,cf]
  intro ρ
  obtain ⟨τ,fix,act⟩ := ah.lift ρ
  obtain ⟨σ,move⟩ := ag.descend τ (fun i => fix (p i))
  refine ⟨σ,fun P => v.injective (Subtype.ext ?_)⟩
  rw [cf,move,act,cf]

theorem tower_wrap (s : Shape a n m) (h : Tower (geometricAction K n m a) xs)
    {N j : ℕ} (lo : 1 ≤ j) (hi : 2*j ≤ N) :
    Tower (geometricAction K (n+(N+N)) (Realize.width m N j) (parts a m N j))
      (xs ++ [(N,j)]) := by
  obtain ⟨_,w⟩ := four_extension K s h.full lo hi
  have t := tower_subset (Λ := Fin N) lo (by rw [Fintype.card_fin]; exact hi)
  rw [Fintype.card_fin] at t
  exact (h.append t).transfer w.same.symm

/-- Each occurrence of a repeated label has its own position. -/
theorem positions {A : Type} {l l' : List A} (p : l.Perm l') :
    ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'.get (e i) = l.get i := by
  induction p with
  | nil => exact ⟨.refl _,fun _ => rfl⟩
  | @cons x l r _ ih =>
    obtain ⟨e,h⟩ := ih
    refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv r.length).symm,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (x :: r).get (e i).succ = (x :: l).get i.succ
      exact h i
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length+2)) (0 : Fin (l.length+1)).succ,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
        rfl
  | trans _ _ i j =>
    obtain ⟨e,h⟩ := i
    obtain ⟨f,g⟩ := j
    exact ⟨e.trans f,fun t => (g (e t)).trans (h t)⟩

theorem valid_perm {l l' : List (List ℕ)} (p : l.Perm l') (v : ValidInput k m l) :
    ValidInput k m l' :=
  ⟨fun u h => v.1 u (p.mem_iff.mpr h),(p.map List.sum).sum_eq.symm.trans v.2⟩

theorem positive_perm {l l' : List (List ℕ)} {d : ℕ} (p : l.Perm l')
    (h : Compute.classify k m l = .positive d xs) :
    Compute.classify k m l' = .positive d xs := by
  let C := AlgebraicClosure ℚ
  obtain ⟨v,pos,card,t,_⟩ := (classify_positive C ..).mp h
  have v' := valid_perm p v
  have s := ((validInput_iff ..).mp v).2
  have s' := ((validInput_iff ..).mp v').2
  obtain ⟨e,he⟩ := positions p
  obtain ⟨f,hf⟩ := relabel C s s' e (fun i => by funext j; rw [rows,rows,he])
  have g := t.transfer hf
  exact (classify_positive C ..).mpr
    ⟨v',pos,(Nat.card_congr f).symm.trans card,g,(incidence_tower_iff C s').mpr g⟩

end ThreePlane.Exchange.Algorithm.Extension
