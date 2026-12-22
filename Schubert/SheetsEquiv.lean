module

public import Schubert.SheetsFields

@[expose] public section

/-!
# Geometric sheets and embeddings of the generic incidence field

Every lift of independent inputs belongs to the prescribed graph chart.
Its entries are independent, so substitution extends uniquely to the whole
source function field. Agreement on input entries suffices for the resulting
embedding to commute with the entire input field.
-/

noncomputable section
namespace Schubert.Sheets
open FrameMap Intrinsic FrameInputs Relative MvPolynomial

variable {k F S E : Type*} [Field k] [Field F] [Field S] [Field E]
  [Algebra k F] [Algebra k S] [Algebra k E]

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra F S] [IsScalarTower k F S]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

variable [Algebra F E] [IsScalarTower k F E]

abbrev Lifts (E : Type*) [Field E] [Algebra F E]
    (y : Target F α β (fun i => Fintype.card β - a i)) :=
  {w : SFrame E α β a // forget w = mapTarget E y}

abbrev Fiber (E : Type*) [Field E] [Algebra F E]
    (y : Target F α β (fun i => Fintype.card β - a i)) :=
  Solutions (Fintype.card α) (planes (mapTarget E y))

omit [Fintype α] [Fintype ι] in
theorem entry_map (u : SFrame S α β a) (f : S →+* E) (j : SrcIdx α β a) :
    entries (sourceMap f u) j = f (entries u j) := by
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

namespace Cover

def toLift (C : Cover k y z) (f : S →ₐ[F] E) : Lifts (a:=a) E y := by
  refine ⟨sourceMap f.toRingHom z,?_⟩
  rw [forget_sourceMap,C.projection]
  apply (tEquiv (a:=a)).injective
  rw [Descent.tEquiv_targetMap]
  change (fun j => f (tEquiv (a:=a) (targetMap (algebraMap F S) y) j)) =
    tEquiv (a:=a) (targetMap (algebraMap F E) y)
  rw [Descent.tEquiv_targetMap,Descent.tEquiv_targetMap]
  exact funext fun j => f.commutes _

theorem toLift_injective (C : Cover k y z) :
    Function.Injective (C.toLift (E:=E)) := by
  intro f g he
  have eq := congrArg Subtype.val he
  change sourceMap f.toRingHom z = sourceMap g.toRingHom z at eq
  have same := ext_on_generators _ C.generate (f.restrictScalars k) (g.restrictScalars k)
    (fun j => (entry_map z f.toRingHom j).symm.trans
      ((congrArg (fun s => entries (a:=a) s j) eq).trans (entry_map z g.toRingHom j)))
  exact AlgHom.ext fun r => DFunLike.congr_fun same r

theorem toLift_surjective (C : Cover k y z) :
    Function.Surjective (C.toLift (E:=E)) := by
  rintro ⟨w,hw⟩
  have hi : AlgebraicIndependent k (values (a:=a) w) := by
    rw [values,hw]
    exact independent_mapTarget E y C.independent
  obtain ⟨e⟩ := Augmented.exists_equiv a C.cap C.total
  obtain ⟨f,hf,_⟩ := map_generators _ C.basis C.generate _ (independent_entries e w hi)
  have lift : sourceMap f.toRingHom z = w := by
    apply entries_injective
    funext j
    rw [entry_map]
    exact hf j
  have comm : f.comp (IsScalarTower.toAlgHom k F S) = IsScalarTower.toAlgHom k F E := by
    apply ext_on_generators _ C.full
    have t := congrArg (fun v => tEquiv (a:=a) (forget v)) lift
    rw [forget_sourceMap,C.projection,hw,Descent.tEquiv_targetMap] at t
    change (fun j => f (tEquiv (a:=a) (targetMap (algebraMap F S) y) j)) =
      tEquiv (a:=a) (targetMap (algebraMap F E) y) at t
    rw [Descent.tEquiv_targetMap,Descent.tEquiv_targetMap] at t
    exact congrFun t
  let g : S →ₐ[F] E :=
    { toRingHom := f.toRingHom, commutes' := fun r => DFunLike.congr_fun comm r }
  exact ⟨g,Subtype.ext lift⟩

def framed (C : Cover k y z) : (S →ₐ[F] E) ≃ Lifts (a:=a) E y :=
  Equiv.ofBijective C.toLift ⟨C.toLift_injective,C.toLift_surjective⟩

/-- The geometric sheets are the actual solution subspaces, with neither
a hidden choice of mark nor a restriction to an unknown open chart. -/
def sheets (C : Cover k y z) : (S →ₐ[F] E) ≃ Fiber (a:=a) E y :=
  C.framed.trans (generic_framed_equiv C.hk C.hm C.cap C.total _
    (independent_mapTarget E y C.independent))

theorem sheets_val (C : Cover k y z) (f : S →ₐ[F] E) :
    (C.sheets f).val = graph (sourceMap f.toRingHom z) := rfl

end Cover
end Schubert.Sheets
