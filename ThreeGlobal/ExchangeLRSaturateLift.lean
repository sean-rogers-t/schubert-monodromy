module

public import ThreeGlobal.ExchangeLRSaturateShape
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Lifting back through missing marks, including the empty-case converse. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

variable {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

theorem intermediate (A B : Submodule L V) (ab : A ≤ B)
    (d : ℕ) (lo : finrank L A ≤ d) (hi : d ≤ finrank L B) :
    ∃ C : Submodule L V, A ≤ C ∧ C ≤ B ∧ finrank L C = d := by
  induction d,lo using Nat.le_induction with
  | base => exact ⟨A,le_rfl,ab,rfl⟩
  | succ d _ ih =>
    obtain ⟨C,l,h,e⟩ := ih (by omega)
    have ne : ¬ B ≤ C := fun k => by have := Submodule.finrank_mono k; omega
    obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
    exact ⟨C ⊔ Submodule.span L {x},l.trans le_sup_left,
      sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)),
      (Submodule.finrank_sup_span_singleton nx).trans (congrArg (·+1) e)⟩

def Admissible (r w : VectorZ ι n) :=
  (∀ v, 0 ≤ r v ∧ r v ≤ w v) ∧ r none = w none ∧
  ∀ b : ArmArrow ι n, r (armSource b) ≤ r (armTarget b)

variable {P : Fiber ar w}

abbrev Mark (P : Fiber ar w) (r : VectorZ ι n) (i : ι) (j : Fin (n+1)) :=
  {U : Submodule L (Fin j.val → L) // U ≤ P.val (some (i,j)) ∧
    (finrank L U : ℤ) = r (some (i,j))}

theorem choose_arm (e : Admissible r w) (P : Fiber ar w) (i : ι) :
    ∃ u : ∀ j, Mark P r i j, ∀ j : Fin n,
      ∀ v ∈ (u j.castSucc).val, (ar i).step j *ᵥ v ∈ (u j.succ).val := by
  classical
  have fill (j : Fin (n+1)) (A : Submodule L (Fin j.val → L))
      (ha : A ≤ P.val (some (i,j))) (lt : (finrank L A : ℤ) ≤ r (some (i,j))) :
      ∃ U : Mark P r i j, A ≤ U.val := by
    have le : r (some (i,j)) ≤ (finrank L (P.val (some (i,j))) : ℤ) :=
      (e.1 _).2.trans_eq (congrFun P.property.2.symm _)
    obtain ⟨C,l,h,eq⟩ := intermediate A _ ha (r (some (i,j))).toNat (by omega)
      (Int.toNat_le.mpr le)
    exact ⟨⟨C,h,by rw [eq,Int.toNat_of_nonneg (e.1 _).1]⟩,l⟩
  obtain ⟨u₀,_⟩ := fill 0 ⊥ bot_le (by rw [finrank_bot,Nat.cast_zero]; exact (e.1 _).1)
  have step (j : Fin n) (U : Mark P r i j.castSucc) :
      ∃ V : Mark P r i j.succ, ∀ v ∈ U.val, (ar i).step j *ᵥ v ∈ V.val := by
    let f := ((ar i).step j).mulVecLin
    have le : U.val.map f ≤ P.val (some (i,j.succ)) :=
      Submodule.map_le_iff_le_comap.mpr (U.property.1.trans (P.property.1 (i,some j)))
    have h : (finrank L (U.val.map f) : ℤ) ≤ r (some (i,j.succ)) := by
      refine le_trans ?_ (e.2.2 (i,some j))
      rw [← show (finrank L U.val : ℤ) = r (armSource (i,some j)) from U.property.2]
      exact Int.ofNat_le.mpr (Submodule.finrank_map_le f U.val)
    obtain ⟨V,hV⟩ := fill _ _ le h
    exact ⟨V,fun v hv => hV ⟨_,hv,rfl⟩⟩
  choose next hnext using step
  refine ⟨Fin.induction (motive := Mark P r i) u₀ next,fun j => ?_⟩
  rw [Fin.induction_succ]
  exact hnext j _

theorem shrink (e : Admissible r w) (P : Fiber ar w) : Nonempty (Fiber ar r) := by
  choose U hU using choose_arm e P
  let X : Packet ι n L := fun v => match v with
    | none => P.val none
    | some (i,j) => (U i j).val
  refine ⟨X,?_,?_⟩
  · rintro ⟨i,_|j⟩
    · exact fun v hv => P.property.1 (i,none) v ((U i (Fin.last n)).property.1 hv)
    exact hU i j
  funext v
  rcases v with _|⟨i,j⟩
  · exact (congrFun P.property.2 none).trans e.2.1.symm
  exact (U i j).property.2

theorem valid [Fintype ι] [CharZero K] (q : Problem K ar r) (P : Fiber ar r) :
    Admissible r (ranks (heights (shape q P)) (centralDim r)) := by
  rw [← shape_rank q P,← rank_hull q P]
  have lo := (rk_nonneg P.val).trans_eq P.property.2
  have hi := P.property.2.symm.le.trans (rk_mono (larger P.property.1))
  refine ⟨fun v => ⟨lo v,hi v⟩,congrFun P.property.2.symm none,fun b => ?_⟩
  rw [← P.property.2]
  exact increasing q.free P.property.1 b

end ThreePlane.Compute.LR.Saturate
