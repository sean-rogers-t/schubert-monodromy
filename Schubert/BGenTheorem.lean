module

public import Schubert.BDiffGenus
public import Schubert.BGenEuler

@[expose] public section

/-!
# Genus and branch values of one-input special Schubert pencils

The inputs consist only of the numerical Schubert problem and a chosen index.
The flag is general, either jointly or after fixing a general stationary tuple.
The main result is `Schubert.Special.one_input_genus`.
-/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal PenZariski
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}

/-- All assertions concern the given incidence and its projection.
The geometric genus is the dimension of the space of holomorphic one-forms.
The section dimensions, the finite CW Euler sum and the common canonical
degree are computed on the same compact connected complex one-manifold. -/
structure Result (P : Flag ℂ α β a i) (d γ B : ℕ) : Prop where
  pencil : PencilTheorem P d
  surface : AnalyticPencil P
  genus : BHol.HasGenus P γ
  sections : BHol.HasGrowth P d γ
  canonical_degree : BForm.HasCanonical P (2 * (γ : ℤ) - 2)
  euler : HasEuler (Total P) (2 - 2 * (γ : ℤ))
  branch : (branchValues P).ncard = B
  hurwitz : B + 2 = 2 * (d + γ)

theorem general_result (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    let k := Fintype.card α
    let m := Fintype.card β
    let d := Presentation.number k m a
    ∃ γ B : ℕ, (γ : ℤ) = g k m (BCut.reduced a i) ∧
      (B : ℤ) = 2 * half k m a i ∧ B + 2 = 2 * (d + γ) ∧
      ∃ U : Set (Flag ℂ α β a i), General U ∧ ∀ P ∈ U, Result P d γ B := by
  intro k m d
  let := (⟨hk.ne'⟩ : NeZero (Fintype.card α))
  obtain ⟨U,gen,ok⟩ := general_data hk hm pos cap total i
  have all (P : Flag ℂ α β a i) (hP : P ∈ U) :
      ∃ γ B : ℕ, (γ : ℤ) = g k m (BCut.reduced a i) ∧
        (B : ℤ) = 2 * half k m a i ∧ Result P d γ B := by
    obtain ⟨H,C,sm⟩ := ok P hP
    obtain ⟨γ,genus,growth,hr⟩ := BHol.analytic_hurwitz H pos cap total hm C sm
    obtain ⟨γ',⟨eul,hr'⟩,_⟩ := pencil_hurwitz H
    rw [show γ' = γ by omega] at eul
    have eq := branch_count P H pos cap total hm C sm
    rw [canonical_eq] at eq
    have gEq : (γ : ℤ) = g (Fintype.card α) (Fintype.card β) (BCut.reduced a i) := by omega
    refine ⟨γ,(branchValues P).ncard,gEq,?_,H,?_,genus,growth,?_,eul,rfl,hr⟩
    · unfold k m
      rw [half_eq _ _ pos cap i]
      omega
    · exact analytic_pencil H pos cap total ⟨C.avoids,C.lines⟩ sm
    rw [gEq,← canonical_eq]
    exact BForm.canonical_formula H pos cap total hm C sm
  obtain ⟨P,hP⟩ := gen.1
  obtain ⟨γ,B,ng,nb,r⟩ := all P hP
  refine ⟨γ,B,ng,nb,r.hurwitz,U,gen,fun Q hQ => ?_⟩
  obtain ⟨γ',B',hg,hb,out⟩ := all Q hQ
  have : γ' = γ := Int.ofNat_injective (hg.trans ng.symm)
  have : B' = B := Int.ofNat_injective (hb.trans nb.symm)
  rwa [‹γ' = γ›,‹B' = B›] at out

/-- The stationary tuple is chosen first. The inner flag condition depends
only on the lower and upper bounds in the moving slot. -/
def InOrder (i : ι) (d γ B : ℕ) : Prop :=
  ∃ S : Set (Fixed α β a i), S.Nonempty ∧ FixedOpen S ∧
    (∀ T, FixedOpen T → T.Nonempty → (S ∩ T).Nonempty) ∧
    ∀ F ∈ S, ∃ U : Set (Flag ℂ α β a i), General U ∧
      (∀ P Q, P.lo = Q.lo → P.hi = Q.hi → (P ∈ U ↔ Q ∈ U)) ∧
      ∀ P ∈ U, Result (withStationary F P) d γ B

theorem order_of_open (hk : 0 < Fintype.card α) (pos : ∀ j, 0 < a j)
    (cap : ∀ j, a j ≤ Fintype.card β)
    {U : Set (Flag ℂ α β a i)} {d γ B : ℕ} (gen : General U)
    (ok : ∀ P ∈ U, Result P d γ B) : InOrder (α:=α) (β:=β) (a:=a) i d γ B := by
  obtain ⟨nu,op,dense⟩ := gen
  refine ⟨stationary '' U,nu.image _,stationary_open op,?_,?_⟩
  · rintro V hv ⟨F,hF⟩
    obtain ⟨R,r,s⟩ := dense _ hv.preimage ⟨withStationary F nu.choose,hF⟩
    exact ⟨_,⟨R,r,rfl⟩,s⟩
  rintro _ ⟨P,hP,rfl⟩
  let F := stationary P
  let V := withStationary F ⁻¹' U
  have nv : V.Nonempty := ⟨P,hP⟩
  have ov := freeze_open F op
  refine ⟨V,⟨nv,ov,fun T ht nt => opens_meet ℂ hk pos cap
      ((openFlags_iff _).mpr ov) ((openFlags_iff _).mpr ht) nv nt⟩,?_,fun _ h => ok _ h⟩
  intro R T lo hi
  have eq : withStationary F R = withStationary F T := PenFlag.Flag.ext lo hi rfl
  change withStationary F R ∈ U ↔ withStationary F T ∈ U
  rw [eq]

end Schubert.BGen

namespace Schubert.Special
open OneInput PenFlag Presentation BGen BCut

/-- One lowered strip and ordinary intersection numbers compute both the
genus and the number of distinct branch values. The equations are in ℤ,
without rounding, division or truncation. -/
theorem one_input_genus (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    let d := number k m a
    ∀ i : Fin s, ∃ γ B : ℕ, (γ : ℤ) = g k m (BCut.reduced a i) ∧
      (B : ℤ) = 2 * half k m a i ∧ B + 2 = 2 * (d + γ) ∧
      BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d γ B ∧
      ∃ U : Set (Flag ℂ (Fin k) (Fin m) a i), General U ∧
        (∃ W : (PenScheme.Ambient ℂ (Fin k) (Fin m) a i).Opens,
          U = PenScheme.point ⁻¹' (W : Set _)) ∧
        ∀ P ∈ U, Result P d γ B := by
  have hk' : 0 < Fintype.card (Fin k) := by simpa
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have cap' : ∀ i, a i ≤ Fintype.card (Fin m) := by simpa
  have tot' : ∑ i, a i = Fintype.card (Fin k) * Fintype.card (Fin m) := by simpa
  intro d i
  have res := general_result hk' hm' pos cap' tot' i
  simp only [Fintype.card_fin] at res
  obtain ⟨γ,B,ng,nb,hr,U,gen,ok⟩ := res
  exact ⟨γ,B,ng,nb,hr,order_of_open hk' pos cap' gen ok,U,gen,gen.scheme_open,ok⟩

end Schubert.Special
