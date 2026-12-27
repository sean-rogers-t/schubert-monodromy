module

public import ThreeGlobal.ExchangeOrientationProjective

/-!
# Moving the chosen prime to the field of specialization

The closed overfields need not be isomorphic. A common overfield
suffices, and no rank or genericity hypothesis besides equality of
the two coefficient kernels is needed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open Branch MvPolynomial ThreePlane.Cover

variable {K L E I J T : Type} [Field K] [Field L] [Field E]

theorem closed_extension [CharZero L] [IsAlgClosed L] [IsAlgClosed E]
    (i : L →+* E) {p : MvPolynomial T L} (h : Irreducible p) :
    Irreducible (map i p) := by
  let : Algebra L E := i.toAlgebra
  let x : Empty → E := Empty.elim
  let D := coordField L x
  have db : D = ⊥ := by
    unfold D coordField
    rw [Set.range_eq_empty,IntermediateField.adjoin_empty]
  have : IsAlgClosed D := by
    rw [db]
    exact IsAlgClosed.of_ringEquiv L _ (IntermediateField.botEquiv L E).symm.toRingEquiv
  have desc (z : E) (_ : z ∈ (⊤ : IntermediateField L E)) (alg : IsAlgebraic D z) :
      z ∈ D := by
    have mem := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure D E)] at mem
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp mem
    exact hc ▸ c.property
  have base : Irreducible (map (algebraMap L D) p) := by
    rw [db]
    apply irreducible_of_map (IntermediateField.botEquiv L E).toRingEquiv.toRingHom
    exact (map_leftInverse (f := (IntermediateField.botEquiv L E).toRingEquiv.toRingHom)
      (g := algebraMap L (⊥ : IntermediateField L E))
      (fun c => (IntermediateField.botEquiv L E).commutes c) p).symm ▸ h
  have pr := irreducible (x := x) le_top desc base
  apply irreducible_of_map (IntermediateField.topEquiv (F := L) (E := E)).symm.toRingEquiv.toRingHom
  rw [map_map] at pr ⊢
  exact pr

variable [Algebra K L] [Algebra K E]
    {x : I → L} {z : I → E} (e : J ≃ I ⊕ T)

theorem plug_map (f : L →ₐ[K] E) (p : MvPolynomial J K) :
    map f.toRingHom (plug K e x p) = plug K e (f ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [plug_C,map_C,plug_C]; exact congrArg C (f.commutes c)
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,plug_X,plug_X]
    cases e j with
    | inl k => rw [Sum.elim_inl,Function.comp_apply,map_C]; rfl
    | inr k => rw [Sum.elim_inr,map_X,Sum.elim_inr]

theorem transfer_prime [Finite I] [CharZero K] [IsAlgClosed L]
    {p : MvPolynomial J K} (hp : Prime (plug K e x p))
    (h : entryIdeal K x = entryIdeal K z) : Prime (plug K e z p) := by
  obtain ⟨F,_,_,_,i,j,_⟩ := common_overfield K L E
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨σ,w⟩ := ThreePlane.Moving.move_tuple_of_ker
    (((entryIdeal_map _ i).trans h).trans (entryIdeal_map _ j).symm)
  let k := σ.toAlgHom.comp i
  have eq : k ∘ x = j ∘ z := funext w
  have r := closed_extension k.toRingHom hp.irreducible
  rw [plug_map,eq,← plug_map] at r
  exact (irreducible_of_map _ r).prime

end ThreePlane.Exchange.CutField
