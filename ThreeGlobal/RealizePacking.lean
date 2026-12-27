module

public import ThreeGlobal.RealizeSquareLift
public import ThreeGlobal.RealizeSpreadFree

/-!
# Completing the rectangular columns with independent tails
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

variable {I J : Type} {u : I → J} {x : I → L} {t : J → L}

theorem extend_free (hi : AlgebraicIndependent K (Sum.elim x t)) :
    AlgebraicIndependent K (Function.extend u x t) := by
  classical
  let z := Function.extend u (Sum.inl : I → I ⊕ J) Sum.inr
  have left (j) : Sum.elim u id (z j) = j := by
    unfold z Function.extend
    split
    next h => exact h.choose_spec
    rfl
  have eq : Function.extend u x t = Sum.elim x t ∘ z := by
    funext j
    simp only [Function.comp_apply,z,Function.extend]
    split <;> rfl
  rw [eq]
  exact hi.comp z (Function.LeftInverse.injective left)

theorem Fixes.extension {τ : L ≃ₐ[K] L} (hx : Fixes τ x) (ht : Fixes τ t) :
    Fixes τ (Function.extend u x t) := by
  intro j
  unfold Function.extend
  split
  · exact hx _
  exact ht _

theorem Fixes.of_extension {τ : L ≃ₐ[K] L} (h : Fixes τ (Function.extend u x t))
    (hu : Function.Injective u) : Fixes τ x := by
  intro i
  have e := h (u i)
  rwa [hu.extend_apply] at e

namespace Spread

variable {N j : ℕ}

abbrev Address (ι : Type) (n N : ℕ) := Entry (Fin 4 ⊕ ι) (Fin (n+(N+N))) (n+(N+N))

abbrev Front (ι : Type) (n N j : ℕ) := Entry ι (Fin (extra N j+n)) (n+(N+N))

def outsideIndex (ι : Type) (n N : ℕ) : Wide n N → Address ι n N :=
  Sum.elim (fun ⟨i,c,a⟩ => (.inl i,⟨c.val,by omega⟩,a))
    (fun ⟨i,c,a⟩ => (.inl (idx i),⟨N+c.val,by omega⟩,a))

def address (ι : Type) (n N j : ℕ) : Front ι n N j ⊕ Wide n N → Address ι n N :=
  Sum.elim (fun ⟨i,c,a⟩ => (.inr i,⟨c.val,by unfold extra at *; omega⟩,a))
    (outsideIndex ι n N)

theorem address_injective : Function.Injective (address ι n N j) := by
  rw [address,Sum.elim_injective]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,c,a⟩ ⟨l,r,b⟩
    simp [Fin.ext_iff]
  · rw [outsideIndex,Sum.elim_injective]
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,c,a⟩ ⟨l,r,b⟩
      simp [Fin.ext_iff]
    · rintro ⟨i,c,a⟩ ⟨l,r,b⟩
      simp [idx,Fin.ext_iff]
    rintro ⟨i,c,a⟩ ⟨l,r,b⟩
    simp [Fin.ext_iff]
    omega
  rintro ⟨i,c,a⟩ (⟨l,r,b⟩|⟨l,r,b⟩) <;> simp [outsideIndex]

variable {w : Aux n N → L} {r : Raw N → L} {y : ShortValues L ι n N j}
  {z : Address ι n N → L}

def pack (r : Raw N → L) (w : Aux n N → L) (z : Address ι n N → L)
    (y : ShortValues L ι n N j) : Address ι n N → L :=
  Function.extend (address ι n N j) (Sum.elim y (output r w)) z

theorem pack_first (i : Fin 4) (a : Fin (n+(N+N))) (b : Fin N) :
    pack r w z y (.inl i,⟨b.val,by omega⟩,a) = first r w i a b :=
  address_injective.extend_apply _ _ (.inr (.inl (i,b,a)))

theorem pack_tail (i : Fin 4) (hi : ¬ i.val < 2) (a : Fin (n+(N+N))) (b : Fin n) :
    pack r w z y (.inl i,⟨N+b.val,by omega⟩,a) = tail r w i a b := by
  let l : Fin 2 := ⟨i.val-2,by omega⟩
  have e : i = idx l := Fin.ext (by change i.val = 2 + (i.val-2); omega)
  rw [e]
  exact address_injective.extend_apply _ _ (.inr (.inr (l,b,a)))

theorem pack_inner (i : ι) (a : Fin (n+(N+N))) (b : Fin (extra N j+n)) :
    pack r w z y (.inr i,⟨b.val,by unfold extra at *; omega⟩,a) = y (i,b,a) :=
  address_injective.extend_apply _ _ (.inl (i,b,a))


end Spread
end ThreePlane.Exchange.Realize
