module

public import ThreeGlobal.RealizeAssemble

/-!
# Realizing every full tower over algebraically closed constants

A four-rectangle extension adds one outer subset action while retaining
the previous action independently over every label. Reassociating these
extensions realizes any finite tower of full symmetric subset actions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

open Letters Spread Equiv Wreath

variable {N j : ℕ} {a : ι → Fin k → ℕ} {g : Frames L ι n N}
  {x : Raw N → E} {w : Aux n N → E} {z : Address ι n N → E}
  {y : ShortValues L ι n N j} [Algebra E L]


variable {F : Type} [Field F] [Algebra K E]
variable [Algebra F L] [IsScalarTower K E L] [Algebra E F] [IsScalarTower E F L]
  [Algebra (ShortRing E ι n N j) F] [IsFractionRing (ShortRing E ι n N j) F]
  [CharZero K] [IsAlgClosed K] [CharZero E] [IsAlgClosed E] [IsAlgClosure F L]
  [Fintype ι]

theorem packed_extension (s : Shape a n m) (full : Full (geometricAction K n m a))
    (lo : 1 ≤ j) (le : j ≤ N)
    (hi : AlgebraicIndependent K (Sum.elim x (Sum.elim w z)))
    (hc : constants (genericMap (ShortRing E ι n N j) F L) = algebraMap E L) :
    ∃ b, Wrap (combined K n m N j a) (subsetAction (Fin N) j) (geometricAction K n m a) b := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have hy := parameter_free hc
  obtain ⟨g,v,total⟩ := array_action (shape s le) (pack_mapped_free hi hy)
  obtain ⟨o,A,out,eqA,eqM⟩ := label_action lo le hi hy (pack_planes total.flags)
  have hw : AlgebraicIndependent K w :=
    hi.comp (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)
  obtain ⟨b,ib,rb,norm⟩ := normalized_Z hw
  obtain ⟨e,inn⟩ := bundle s full lo le hc (pack_front total.flags) out.pos eqA eqM ib rb norm
  exact assemble s le total out inn eqA

theorem ambient_extension (s : Shape a n m) (full : Full (geometricAction K n m a))
    (lo : 1 ≤ j) (le : j ≤ N)
    (hi : AlgebraicIndependent K (Sum.elim x (Sum.elim w z))) :
    ∃ b, Wrap (combined K n m N j a) (subsetAction (Fin N) j) (geometricAction K n m a) b := by
  let R := ShortRing E ι n N j
  let F := FractionRing R
  let L := AlgebraicClosure F
  exact packed_extension (F := F) (L := L) s full lo le hi rfl

theorem independent_constants (K I : Type) [Field K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsAlgClosed E) (x : I → E),
      AlgebraicIndependent K x := by
  let R := MvPolynomial I K
  let F := FractionRing R
  let E := AlgebraicClosure F
  let f := IsScalarTower.toAlgHom K F E
  exact ⟨E,inferInstance,inferInstance,inferInstance,_,
    (free_variables K I).map (f := f) f.injective.injOn⟩

theorem four_extension (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : FourExtension K := by
  intro ι _ n m k a s full j N lo hi
  obtain ⟨E,_,_,_,u,hu⟩ := independent_constants K (Raw N ⊕ Aux n N ⊕ Address ι n N)
  have : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  let x := u ∘ Sum.inl
  let w := u ∘ Sum.inr ∘ Sum.inl
  let z := u ∘ Sum.inr ∘ Sum.inr
  have eq : Sum.elim x (Sum.elim w z) = u := by
    funext i
    rcases i with i|(i|i) <;> rfl
  exact ambient_extension (x := x) (w := w) (z := z) s full lo (by omega : j ≤ N) (eq.symm ▸ hu)

theorem realize (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {Q Ω : Type} [Group Q]
    {π : Q →* Perm Ω} (h : Full π) : Occurs K π :=
  FourExtension.realize (four_extension K) h

end ThreePlane.Exchange.Realize
