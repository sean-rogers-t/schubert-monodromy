module

public import Schubert.BGenTrans
public import Schubert.BCutGeneral

@[expose] public section

/-! # Fixed test sections for the genus and branch formulas -/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {Y : ℂ → Total P} {n : ℕ} {D : GraphData Y n}

/-- Plücker degree of the one-dimensional problem. -/
def h (k m : ℕ) (b : ι → ℕ) := Presentation.number k m (BCut.add b)

/-- Degree of the jth recorded line. A fixed one-dimensional input contributes zero. -/
def q (k m : ℕ) (b : ι → ℕ) (j : ι) :=
  if b j < m then Presentation.number k m (raiseAt b j) else 0

omit [Fintype ι] in
theorem raise_i (pos : ∀ j, 0 < a j) (i : ι) : raiseAt (reduced a i) i = a := by
  funext j
  by_cases e : j = i
  · subst j; simp [raiseAt,reduced,Nat.sub_add_cancel (pos i)]
  simp [raiseAt,reduced,e]

theorem qi (k m : ℕ) (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ m) (i : ι) :
    q k m (reduced a i) i = Presentation.number k m a := by
  have : reduced a i i < m := by
    rw [reduced,ite_eq_left (show i = i from rfl)]
    have := pos i
    have := cap i
    omega
  rw [q,ite_eq_left this,raise_i pos]

structure Slice (P : Flag ℂ α β a i) (j : ι) where
  T : Submodule ℂ (V α β)
  le : T ≤ W P j
  l : W P j →ₗ[ℂ] ℂ
  ker : ∀ x, l x = 0 ↔ (x : V α β) ∈ T
  finite : (cut P T).Finite
  count : (cut P T).ncard = q (Fintype.card α) (Fintype.card β) (reduced a i) j
  transverse : ∀ z : Total P, z ∈ cut P T → reduced a i j < Fintype.card β ∧
    Counted (raiseAt (reduced a i) j) (Function.update (W P) j T)

structure Sections (P : Flag ℂ α β a i) where
  T : Submodule ℂ (V α β)
  τ : E β →ₗ[ℂ] V α β
  ρ : V α β →ₗ[ℂ] E α
  inj : Function.Injective τ
  range : LinearMap.range τ = T
  ker : LinearMap.ker ρ = T
  pl : Counted (BCut.add (reduced a i)) (BCut.insert (W P) T)
  finite : (cut P T).Finite
  count : (cut P T).ncard = h (Fintype.card α) (Fintype.card β) (reduced a i)
  sl : ∀ j, Slice P j

section
variable {Z K : Type} [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]

theorem from_quotient (T : Submodule ℂ Z)
    (eq : finrank ℂ T + finrank ℂ K = finrank ℂ Z) :
    ∃ u : Z →ₗ[ℂ] K, LinearMap.ker u = T := by
  have hd := T.finrank_quotient_add_finrank
  let e : (Z ⧸ T) ≃ₗ[ℂ] K := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨e.toLinearMap.comp T.mkQ,?_⟩
  ext x
  change e (T.mkQ x) = 0 ↔ x ∈ T
  rw [← e.map_zero,e.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero T

end

theorem functional {S T : Submodule ℂ (V α β)} (le : T ≤ S)
    (eq : finrank ℂ T + 1 = finrank ℂ S) :
    ∃ l : S →ₗ[ℂ] ℂ, ∀ x, l x = 0 ↔ (x : V α β) ∈ T := by
  obtain ⟨l,hl⟩ := from_quotient (K:=ℂ) (T.comap S.subtype)
    (by rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq,finrank_self,eq])
  exact ⟨l,fun x => by rw [← LinearMap.mem_ker,hl]; rfl⟩

omit [Fintype ι] [Fintype α] in
theorem in_hyper (P : Flag ℂ α β a i) (j : ι) {T : Submodule ℂ (V α β)} (le : T ≤ W P j)
    (H : Submodule ℂ (V α β)) :
    (∀ l, Meets H (Function.update (W P) j T l)) ↔ (∀ l, Meets H (W P l)) ∧ Meets H T := by
  constructor
  · intro f
    have hit := f j
    rw [Function.update_self] at hit
    refine ⟨fun l => ?_,hit⟩
    by_cases e : l = j
    · subst l
      obtain ⟨x,hx,h,n⟩ := hit
      exact ⟨x,le hx,h,n⟩
    simpa only [Function.update_of_ne e] using f l
  rintro ⟨f,hit⟩ l
  by_cases e : l = j
  · subst l; rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact f l

theorem slices (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (C : Cuts P) (j : ι) : Nonempty (Slice P j) := by
  have clean : Clean P := ⟨C.avoids,C.lines⟩
  have hd : finrank ℂ (W P j) + reduced a i j = Fintype.card β + 1 := Wdim pos cap P j
  by_cases e : reduced a i j < Fintype.card β
  · obtain ⟨T,le,ct⟩ := C.hyper j e
    have ht := ct.dim j
    rw [Function.update_self,raiseAt,ite_eq_left (show j = j from rfl)] at ht
    have eq : finrank ℂ T + 1 = finrank ℂ (W P j) := by omega
    obtain ⟨l,hl⟩ := functional le eq
    obtain ⟨fin,cnt⟩ := clean.cut_count ct (in_hyper P j le)
    exact ⟨T,le,l,hl,fin,by rwa [q,ite_eq_left e],fun _ _ => ⟨e,ct⟩⟩
  have dim := rb cap i j
  obtain ⟨l,hl⟩ := functional (bot_le : (⊥ : Submodule ℂ _) ≤ W P j) (by rw [finrank_bot,zero_add]; exact (Nat.add_right_cancel (hd.trans (by rw [le_antisymm dim (le_of_not_gt e),add_comm]))).symm)
  have emp : cut P ⊥ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨x,hx,_,n⟩
    exact n hx
  refine ⟨⊥,bot_le,l,hl,by rw [emp]; exact Set.finite_empty,?_,?_⟩
  · rw [q,ite_eq_right e,emp,Set.ncard_empty]
  · rintro z ⟨x,hx,_,n⟩
    exact (n hx).elim

theorem sections (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (hm : 0 < Fintype.card β) (C : Cuts P) : Nonempty (Sections P) := by
  have clean : Clean P := ⟨C.avoids,C.lines⟩
  obtain ⟨T,ct⟩ := C.plucker
  have ht := ct.dim none
  change finrank ℂ T = 1 + (Fintype.card β - 1) at ht
  have hd : finrank ℂ T = Fintype.card β := by omega
  let τ : E β ≃ₗ[ℂ] T := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,hd])
  have rt : LinearMap.range (T.subtype.comp τ.toLinearMap) = T := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr τ.surjective),
      Submodule.range_subtype]
  obtain ⟨ρ,kr⟩ := from_quotient (K:=E α) T (by
    rw [hd,finrank_pi,finrank_prod,finrank_pi,finrank_pi,add_comm])
  have iff (H : Submodule ℂ (V α β)) :
      (∀ l, Meets H (BCut.insert (W P) T l)) ↔ (∀ j, Meets H (W P j)) ∧ Meets H T :=
    ⟨fun f => ⟨fun j => f (some j),f none⟩,fun h l => by cases l with
      | some j => exact h.1 j
      | none => exact h.2⟩
  obtain ⟨fin,cnt⟩ := clean.cut_count ct iff
  exact ⟨T,T.subtype.comp τ.toLinearMap,ρ,T.subtype_injective.comp τ.injective,
    rt,kr,ct,fin,cnt,fun j => Classical.choice (slices pos cap C j)⟩

end Schubert.BGen
