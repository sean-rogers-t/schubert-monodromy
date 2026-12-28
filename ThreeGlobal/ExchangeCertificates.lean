module

public import ThreeGlobal.ExchangeCodes
public import ThreeGlobal.ExchangeExistence

/-!
# Executable certificates over the generic parameter field

A positive certificate codes a polynomial h, polynomial coordinates and one
quotient per equation. A negative certificate codes one multiplier per equation.
The verifier rejects a constant modulus, even if every divisibility test passes.
-/

@[expose] public section
namespace ThreePlane.Compute.Code
open MvPolynomial
variable {T σ : Type} [DecidableEq T]

abbrev Yes (p : List (Term T σ)) := Uni T × (σ → Uni T) × (Fin p.length → Uni T)
abbrev No (p : List (Term T σ)) := Fin p.length → Multi T σ

def checkYes (p : List (Term T σ)) (w : Yes p) : Bool :=
  let o := Raw.ops (RF.ops T) Unit
  nonconstant w.1 && decide (∀ i : Fin p.length,
    o.eq (uni w.2.1 (p.get i)) (o.mul w.1 (w.2.2 i)) = true)

def checkNo [DecidableEq σ] (p : List (Term T σ)) (g : No p) : Bool :=
  let o := Raw.ops (RF.ops T) σ
  o.eq ((List.ofFn fun i => o.mul (g i) (multi (p.get i))).foldr o.add (o.num 0)) (o.num 1)

variable (E : Type) [Field E] [Algebra (Base T) E] [IsAlgClosed E]
    [Fintype σ] (p : List (Term T σ))

omit [DecidableEq T] [Fintype σ] [IsAlgClosed E] in
theorem sat_poly :
    Sat (algebraMap (Base T) E ∘ params) p ↔
      ∃ x : σ → E, ∀ f ∈ p.map poly, aeval x f = 0 := by
  simp only [Sat, List.forall_mem_map, map_poly]

theorem yes_iff : (∃ w, checkYes p w = true) ↔
    Sat (algebraMap (Base T) E ∘ params) p := by
  rw [sat_poly E, positive_iff E]
  simp only [checkYes, Bool.and_eq_true, nonconstant_iff, decide_eq_true_eq,
    modelU.eq, modelU.mul, read_uni, List.forall_mem_map]
  constructor
  · rintro ⟨⟨h,y,q⟩,hh,hq⟩
    refine ⟨_,readU ∘ y,hh,fun f hf => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact ⟨readU (q i), hq i⟩
  · rintro ⟨h,y,hh,hy⟩
    obtain ⟨u,rfl⟩ := modelU.onto h
    choose Y hY using fun i => modelU.onto (y i)
    choose q hq using fun i => hy (p.get i) (p.get_mem i)
    choose Q hQ using fun i => modelU.onto (q i)
    refine ⟨⟨u,Y,Q⟩,hh,fun i => ?_⟩
    change aeval (readU ∘ Y) _ = readU u * readU (Q i)
    rw [show readU ∘ Y = y from funext hY, hQ, hq]

variable [DecidableEq σ]

omit [Fintype σ] in
private theorem fold_read (l : List (Multi T σ)) :
    readM (l.foldr (Raw.ops (RF.ops T) σ).add ((Raw.ops (RF.ops T) σ).num 0)) =
    (l.map readM).sum := by
  induction l with
  | nil => simp only [List.foldr_nil, modelM.num, Int.cast_zero, List.map_nil, List.sum_nil]
  | cons a t ih => rw [List.foldr_cons, modelM.add, ih, List.map_cons, List.sum_cons]

omit [Fintype σ] in
theorem checkNo_iff (g : No p) : checkNo p g = true ↔
    ∑ i, readM (g i) * poly (p.get i) = 1 := by
  simp only [checkNo, modelM.eq, fold_read, List.map_ofFn, Fin.sum_ofFn,
    Function.comp_apply, modelM.mul, read_multi, modelM.num, Int.cast_one]

theorem no_iff : (∃ w, checkNo p w = true) ↔
    ¬ Sat (algebraMap (Base T) E ∘ params) p := by
  rw [sat_poly E, negative_iff E]
  let e := (Fin.castOrderIso (List.length_map (f := poly) (as := p)).symm).toEquiv
  have get (i : Fin p.length) : (p.map poly).get (e i) = poly (p.get i) := by
    simp [e]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨fun j => readM (g (e.symm j)), ?_⟩
    refine Eq.trans (Fintype.sum_equiv e _ _ (fun i => ?_)).symm ((checkNo_iff p g).mp hg)
    simp only [Equiv.symm_apply_apply, get]
  · rintro ⟨g,hg⟩
    choose G hG using fun i => modelM.onto (g (e i))
    refine ⟨G, (checkNo_iff p G).mpr (Eq.trans (Fintype.sum_equiv e _ _ (fun i => ?_)) hg)⟩
    rw [hG, get]

end ThreePlane.Compute.Code
