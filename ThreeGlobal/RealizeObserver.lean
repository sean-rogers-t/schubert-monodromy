module

public import ThreeGlobal.RealizeJoint

/-!
# Sign generators inside a field of solution coordinates

Artin's argument can use polynomial functions in the finite list of
solutions. The resulting generator is fixed by every automorphism
fixing all solution coordinates, even if it moves the base parameters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv MvPolynomial Finset

variable {L F P Y J : Type} [Field L] [Field F] [Algebra F L] [Group P]
  {f : (L ≃ₐ[F] L) →* P} {α : P →* Perm Y} {obs : Y → J → L}

def Reads (obs : Y → J → L) (τ : L ≃+* L) (r : Perm Y) : Prop :=
  ∀ y j, τ (obs y j) = obs (r y) j

def readAt (obs : Y → J → L) (r : Perm Y) : MvPolynomial (Y × J) ℤ →+* L :=
  eval₂Hom (Int.castRingHom L) (fun u => obs (r u.1) u.2)

theorem Reads.eval {τ : L ≃+* L} {r : Perm Y} (h : Reads obs τ r)
    (s : Perm Y) (p : MvPolynomial (Y × J) ℤ) :
    τ (readAt obs s p) = readAt obs (r*s) p := by
  have eq : τ.toRingHom.comp (readAt obs s) = readAt obs (r*s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change τ (readAt obs s (C a)) = _
      rw [readAt,readAt,eval₂Hom_C,eval₂Hom_C]
      exact map_intCast τ a
    rintro ⟨y,j⟩
    change τ (readAt obs s (X (y,j))) = _
    rw [readAt,readAt,eval₂Hom_X',eval₂Hom_X']
    exact h _ _
  exact DFunLike.congr_fun eq p

theorem signed_read [Finite P] (faith : Function.Injective α)
    (sep : Function.Injective obs) (χ : P →* ℤˣ) :
    ∃ z : L, z ≠ 0 ∧ ∀ (τ : L ≃+* L) (a : P), Reads obs τ (α a) →
      τ z = scalarSign L (χ a) * z := by
  let := Fintype.ofFinite P
  let h (p : P) := (readAt obs (α p)).toMonoidHom
  have inj : Function.Injective h := by
    intro a b eq
    apply faith
    apply Perm.ext
    intro y
    apply sep
    funext j
    have v := DFunLike.congr_fun eq (X (y,j))
    change readAt obs (α a) _ = readAt obs (α b) _ at v
    rwa [readAt,readAt,eval₂Hom_X',eval₂Hom_X'] at v
  have lin := (linearIndependent_monoidHom _ L).comp h inj
  let c (p : P) := scalarSign L (χ p)
  have nz : ∃ x, ∑ p, c p * readAt obs (α p) x ≠ 0 := by
    by_contra bad
    have zero : ∑ p, c p • (h p : MvPolynomial (Y × J) ℤ → L) = 0 := by
      funext x
      rw [Finset.sum_apply]
      exact Classical.byContradiction fun ne => bad ⟨x,ne⟩
    have one : c 1 = 0 := (Fintype.linearIndependent_iff.mp lin) c zero 1
    unfold c at one
    rw [map_one,map_one] at one
    exact one_ne_zero one
  obtain ⟨x,hx⟩ := nz
  let z := ∑ p, c p * readAt obs (α p) x
  refine ⟨z,hx,fun τ a hm => ?_⟩
  have hsum : z = ∑ p, c (a*p) * readAt obs (α (a*p)) x :=
    (Equiv.sum_comp (Equiv.mulLeft a) (fun p => c p * readAt obs (α p) x)).symm
  change τ z = c a * z
  conv_rhs => rw [hsum,mul_sum]
  unfold z
  rw [map_sum]
  refine sum_congr rfl (fun p _ => ?_)
  have ha : τ (c p) = c p := map_sign τ.toRingHom _
  have hc : c a * c (a*p) = c p := by
    unfold c
    rw [map_mul,map_mul,← mul_assoc,← map_mul,Int.units_mul_self,map_one,one_mul]
  rw [map_mul,ha,← mul_assoc,hc,map_mul,hm.eval]

theorem radical_read [Finite P] [IsGalois F L] (faith : Function.Injective α)
    (sep : Function.Injective obs) (move : ∀ g, Reads obs g.toRingEquiv (α (f g))) (χ : P →* ℤˣ) :
    ∃ x : F, Radical (MonoidHom.id (L ≃ₐ[F] L)) f χ x ∧
      ∀ τ : L ≃+* L, Reads obs τ 1 → τ (algebraMap F L x) = algebraMap F L x := by
  obtain ⟨z,nz,hz⟩ := signed_read faith sep χ
  have fixed (g : L ≃ₐ[F] L) : g (z^2) = z^2 := by
    have eq : g z = _ := hz _ _ (move g)
    rw [map_pow,eq,mul_pow,← map_pow,Int.units_sq,map_one,one_mul]
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr fixed)
  refine ⟨x,⟨z,nz,hx,fun g => hz _ _ (move g)⟩,fun τ h => ?_⟩
  have eq := hz τ 1 (by rw [map_one]; exact h)
  rw [hx,map_pow,eq,map_one,map_one,one_mul]

end ThreePlane.Exchange.Realize
