module

public import ThreeGlobal.ExchangeScalarBase
public import ThreeGlobal.ExchangeSeparateGeneric
public import ThreeGlobal.ExchangeTranscend
public import ThreeGlobal.ExchangeScalarCount

/-! A single scalar projection is enough. Enlarge the coefficient
field by an independent parameter, never the list of original tuples.
The field extension contributes no new points to a finite locus. -/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open QF Separate
variable {T σ E : Type} [Field E]

def addParam : Term T σ → Term (Option T) σ
  | .lit n => .lit n
  | .par i => .par (some i)
  | .var i => .var i
  | .plus p q => .plus (addParam p) (addParam q)
  | .times p q => .times (addParam p) (addParam q)

def enlarge : QF T σ → QF (Option T) σ
  | .truth => .truth
  | .falsity => .falsity
  | .eq0 p => .eq0 (addParam p)
  | .ne0 p => .ne0 (addParam p)
  | .and p q => .and (enlarge p) (enlarge q)
  | .or p q => .or (enlarge p) (enlarge q)

theorem enlarged (x : T → E) (u : E) (y : σ → E) (p : QF T σ) :
    Holds (fun i : Option T => i.elim u x) y (enlarge p) ↔ Holds x y p := by
  have eq (a : Term T σ) :
      Term.eval (fun i : Option T => i.elim u x) y (addParam a) = Term.eval x y a := by
    induction a <;> simp [addParam,Term.eval, *]
  induction p <;> simp only [enlarge,Holds, *]

variable [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]
    [IsAlgClosed E] [CharZero E]

def genericCount (p : QF T σ) : ℕ :=
  countValues genericLinear (enlarge p)

theorem genericCount_eq (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ)
    (fin : {w | Holds x w p}.Finite) :
    genericCount p = Nat.card {w // Holds x w p} := by
  obtain ⟨L,_,_,_,_,u,hu,hi⟩ := with_parameter x hx
  let X : Option T → L := fun i => i.elim u (algebraMap E L ∘ x)
  let φ : (σ → E) → σ → L := fun y => algebraMap E L ∘ y
  let S := {w | Holds x w p}
  have eq : {w | Holds X w (enlarge p)} = φ '' S := by
    refine Eq.trans ?_ (stable L x p fin)
    exact Set.ext fun y => enlarged (algebraMap E L ∘ x) u y p
  have ft : {w | Holds X w (enlarge p)}.Finite := eq.symm ▸ fin.image φ
  let ψ := fun y : σ → L => Term.eval X y genericLinear
  have inj : Function.Injective (ψ ∘ φ) := generic_inj x u hu
  rw [genericCount,countValues_eq X hi _ _ ft,eq,Set.image_image]
  exact (Set.ncard_image_of_injective S inj).trans (Nat.card_coe_set_eq S).symm

end ThreePlane.Compute.Scalar
