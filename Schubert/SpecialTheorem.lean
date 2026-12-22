module

public import Schubert.SpecialDegree
public import Schubert.PresentationBasis
public import Schubert.AnalyticBranch

@[expose] public section

/-!
# Direct ramification and the full symmetric group

All input planes and solutions are unframed in the topological statement.
The number d uses only the Schubert product, independently of the map.
The two branch assertions concern the generic divisor point and an open
family of actual complex inputs. See the accompanying scheme statements
for the reduced immersion and the local fiber algebras.
-/

noncomputable section
namespace Schubert.Special
open AlgebraicGeometry Global Relative Divisorial Presentation Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

/-- The fundamental group acts on all solutions over each transverse
tuple. Numbering them in any order gives the full symmetric group. -/
def FullAction (α β : Type) [Fintype α] [Fintype β] (a : ι → ℕ) (d : ℕ) : Prop :=
  IsOpen {B : Space α β a | Transverse (a:=a) B} ∧
  PathConnectedSpace (Locus α β a) ∧
  ∃ cov : IsCoveringMap (project α β a), ∀ B : Locus α β a,
    let S := Solutions (Fintype.card α) (underlying B.val)
    Finite S ∧ Nat.card S = d ∧ Function.Surjective (action cov B) ∧
    Nonempty (S ≃ Fin d) ∧ ∀ e : S ≃ Fin d,
      Function.Surjective (e.permCongrHom.toMonoidHom.comp (action cov B))

/-- Here d is the number of sheets over the unbranched open. -/
def SimpleBranch (α β : Type) [Fintype α] [Fintype β] (a : ι → ℕ) (d : ℕ) : Prop :=
  IsIrreducible (closure (ramificationSet ℂ α β a)) ∧
  IsIrreducible (closure (branchSet ℂ α β a)) ∧
  (∃ x ∈ ramificationSet ℂ α β a,
    let b := Relative.projection ℂ α β a x
    IsGenericPoint x (closure (ramificationSet ℂ α β a)) ∧
    IsGenericPoint b (closure (branchSet ℂ α β a)) ∧
    Order.coheight x = 1 ∧ Order.coheight b = 1 ∧
    (∀ y ∈ ramificationSet ℂ α β a, Relative.projection ℂ α β a y = b → y = x) ∧
    Function.Bijective ((Relative.projection ℂ α β a).residueFieldMap x).hom ∧
    RationalAt ℂ α β a b ∧ IndexTwo ℂ x ∧ Stalk.SquareAt (Relative.projection ℂ α β a) x) ∧
  (∃ V : (Relative.Base ℂ α β a).Opens, V ≤ finiteOpen ℂ α β a ∧
    let U := {B : Space α β a | inputPoint (a:=a) B ∈ V ∧ ¬ Transverse (a:=a) B}
    U.Nonempty ∧ IsLocallyClosed U ∧
    closure (inputPoint (a:=a) '' U) = closure (branchSet ℂ α β a) ∧
    ∀ B ∈ U, Finite (Solutions (Fintype.card α) (underlying B)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = d ∧
      (∃! H : Solutions (Fintype.card α) (underlying B), ¬ Intrinsic.Regular H.val (underlying B)) ∧
      SimpleInput ℂ (a:=a) B)

include hk hm pos cap total in
theorem full : FullAction α β a (sheetCount ℂ α β a hk) := by
  obtain ⟨op,pc,cov,res⟩ := transverse_theorem hk hm cap total pos
  refine ⟨op,pc,cov,fun B => ?_⟩
  obtain ⟨fin,sz,_,sur⟩ := res B
  let := Fintype.ofFinite (Solutions (Fintype.card α) (underlying B.val))
  refine ⟨fin,sz,sur,⟨Fintype.equivFinOfCardEq ?_⟩,
    fun e => e.permCongrHom.surjective.comp sur⟩
  exact (Nat.card_eq_fintype_card).symm.trans sz

include hk hm pos cap total in
theorem simple (hd : 1 < sheetCount ℂ α β a hk) :
    SimpleBranch α β a (sheetCount ℂ α β a hk) := by
  obtain ⟨ir,ib,gen⟩ := branch_theorem ℂ hk hm pos cap total hd
  exact ⟨ir,ib,gen,branch_inputs hk hm pos cap total hd⟩

include hk hm pos cap total in
/-- The direct theorem, with the degree fixed by the integral Schubert
presentation and no geometric premises. -/
theorem main :
    letI : NeZero (Fintype.card α) := ⟨hk.ne'⟩
    let k := Fintype.card α
    let m := Fintype.card β
    let d := Presentation.number k m a
    let P := ∏ i, sigma k m (a i)
    integrate k m P = (d : ℤ) ∧
    (∀ z : ℤ, P = z • Presentation.point k m ↔ z = (d : ℤ)) ∧
    0 < d ∧ (d = 1 ↔ Boundary.Small k m a) ∧
    FullAction α β a d ∧
    (∀ b : Relative.Base ℂ α β a, b ∉ finiteOpen ℂ α β a → 2 ≤ Order.coheight b) ∧
    (d = 1 → branchSet ℂ α β a = ∅ ∧ Etale (Relative.projection ℂ α β a ∣_ finiteOpen ℂ α β a)) ∧
    (1 < d → SimpleBranch α β a d) := by
  let : NeZero (Fintype.card α) := ⟨hk.ne'⟩
  dsimp only
  rw [← count hk hm cap total ℂ]
  obtain ⟨deg,coeff⟩ := intersection_number hk hm cap total ℂ
  obtain ⟨hp,one,_⟩ := degree_classification ℂ hk hm pos cap total
  exact ⟨deg,coeff,hp,one,full hk hm pos cap total,nonfinite_codimension ℂ hk hm cap total,
    degree_one ℂ hk hm pos cap total,simple hk hm pos cap total⟩

end Schubert.Special
