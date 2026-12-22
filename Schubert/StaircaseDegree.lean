module

public import Schubert.StaircaseEnumeration
public import Schubert.StaircasePosition
public import Schubert.StaircaseCount
public import Schubert.TopologicalMonodromy

@[expose] public section

/-!
# Geometric degree equals the Pieri number

No intersection-product formula is a hypothesis here. The calculation
uses two analytic inverse theorems, the strict antidiagonal limit of the
rank condition, and compactness of unit column representatives.
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


theorem good_value {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), P t)
    {bad : Set ℂ} (hc : bad.Countable) : ∃ t ∉ bad, P t := by
  obtain ⟨U,hu,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨t,nt,γ,hγ⟩ := Analytic.small_antipodes (s:=badᶜ) (by simpa) U hu
  have p : t ∈ U ∩ badᶜ := by simpa using hγ 0
  exact ⟨t,p.2,inc ⟨p.1,nt⟩⟩

theorem projective_count (H : Position K L a) (total : ∑ i, a i = k*m)
    (d : ℕ) (bad : Set ℂ) (hc : bad.Countable)
    (cnt : ∀ t ∉ bad, ∃ (S : Type) (_ : Finite S) (f : Admissible K t → S),
      Nat.card S = d ∧ Function.Surjective f ∧ (∀ X Y, f X = f Y ↔ ColumnEq X.val Y.val)) :
    d = Pieri.degree k m a := by
  obtain ⟨t,ht,X,inj,sur⟩ := good_value (H.enumeration total) hc
  obtain ⟨S,_,f,ct,onto,eq⟩ := cnt t ht
  have bij : Function.Bijective (f ∘ X) := by
    constructor
    · exact fun c d h => inj c d ((eq _ _).mp h)
    · intro s
      obtain ⟨Y,rfl⟩ := onto s
      obtain ⟨c,hc⟩ := sur Y
      exact ⟨c,(eq _ _).mpr hc⟩
  exact ct.symm.trans ((Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans (card total))

theorem degree_fin (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < Fintype.card (Fin k)) (hm : 0 < Fintype.card (Fin m))
    (cap : ∀ i, a i ≤ Fintype.card (Fin m))
    (total : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m)) :
    Divisorial.sheetCount ℂ (Fin k) (Fin m) a hk = Pieri.degree k m a := by
  have := Analytic.complex_uncountable
  obtain ⟨y⟩ := Analytic.nonempty_base ℂ (Fin k) (Fin m) a
  obtain ⟨L,⟨H⟩⟩ := exists_position (by simpa using hk : 0 < k)
    (a:=a) (by simpa using cap) y.val y.property
  obtain ⟨bad,hc,cnt⟩ := count_tuple hk hm cap total y.val y.property
  rw [← Analytic.same_degree hk hm cap total]
  exact projective_count H (by simpa using total) _ bad hc cnt

end Schubert.Staircase
