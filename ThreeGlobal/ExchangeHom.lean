module

public import ThreeGlobal.ExchangeHomBase

/-!
# The Euler pairing from the subquotient differential

Rank-nullity computes both the image of a morphism and the rank of
the differential itself. The zero-kernel and surjectivity tests thus
give opposite Euler inequalities and coincide in the balanced case.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}

section RankNullity

variable {V W : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]

omit [FiniteDimensional L W] in
private theorem dim_map (f : V →ₗ[L] W) (B : Submodule L V) :
    finrank L (B.map f) + finrank L ↥(B ⊓ f.ker) = finrank L B := by
  rw [← Nat.cast_inj (R := Cardinal), Nat.cast_add, finrank_eq_rank, finrank_eq_rank,
    finrank_eq_rank]
  exact f.rank_map_add_rank_inf_ker B

/-- Compute the rank of B → W/C in the original ambient spaces. -/
theorem dim_image (f : V →ₗ[L] W) (B : Submodule L V) (C : Submodule L W) :
    (finrank L B : ℤ) - finrank L ↥(B ⊓ C.comap f) =
      (finrank L ↥(C ⊔ B.map f) : ℤ) - finrank L C := by
  have hz : C.map C.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero C).mpr hx
  have h := dim_map (C.mkQ.comp f) B
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comp] at h
  have h' := dim_map C.mkQ (C ⊔ B.map f)
  rw [Submodule.ker_mkQ, inf_of_le_right le_sup_left, Submodule.map_sup, hz, bot_sup_eq] at h'
  omega

/-- For f inducing a map Q/P → S/R, express the dimension difference
as the kernel dimension minus the cokernel dimension. -/
private theorem defects (f : V →ₗ[L] W) (P Q : Submodule L V) (R S : Submodule L W)
    (pq : P ≤ Q) (rs : R ≤ S)
    (pr : ∀ x ∈ P, f x ∈ R) (qs : ∀ x ∈ Q, f x ∈ S) :
    ∃ h k : ℤ, 0 ≤ h ∧ 0 ≤ k ∧
      ((finrank L Q : ℤ) - finrank L P) - ((finrank L S : ℤ) - finrank L R) = h - k ∧
      ((∀ x ∈ Q, f x ∈ R → x ∈ P) ↔ h = 0) ∧
      ((∀ y ∈ S, ∃ x ∈ Q, y - f x ∈ R) ↔ k = 0) := by
  let K := Q ⊓ R.comap f
  let J := R ⊔ Q.map f
  have pk : P ≤ K := le_inf pq (fun _ hx => pr _ hx)
  have js : J ≤ S := sup_le rs (Submodule.map_le_iff_le_comap.mpr fun _ hx => qs _ hx)
  have hp := Submodule.finrank_mono pk
  have hs := Submodule.finrank_mono js
  have he : (finrank L Q : ℤ) - finrank L K = (finrank L J : ℤ) - finrank L R :=
    dim_image f Q R
  refine ⟨(finrank L K : ℤ) - finrank L P, (finrank L S : ℤ) - finrank L J,
    by omega, by omega, by omega, ?_, ?_⟩
  · constructor
    · intro hi
      have eq : K = P := le_antisymm (fun x hx => hi x hx.1 hx.2) pk
      rw [eq, sub_self]
    intro hz x hx hfx
    rw [Submodule.eq_of_le_of_finrank_le pk (by omega)]
    exact ⟨hx,hfx⟩
  constructor
  · intro ho
    have eq : S = J := by
      refine le_antisymm ?_ js
      intro y hy
      obtain ⟨x,hx,hfx⟩ := ho y hy
      exact Submodule.mem_sup.mpr ⟨_,hfx,_,⟨x,hx,rfl⟩,sub_add_cancel _ _⟩
    rw [eq, sub_self]
  intro hz y hy
  rw [← Submodule.eq_of_le_of_finrank_le js (by omega)] at hy
  obtain ⟨z,hz,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  exact ⟨x,hx,by rwa [add_sub_cancel_right]⟩

end RankNullity

variable {A B C D : Packet ι n L} {ar : ι → Arrows n L}

/-- A morphism B/A → D/C produces the kernel I/A and the image J/C.
Excluding nonzero ranks common to such a quotient and subobject suffices. -/
theorem homZero_of_ranks (hb : preserved ar B) (hc : preserved ar C)
    (ab : A ≤ B) (cd : C ≤ D)
    (kill : ∀ I J : Packet ι n L, preserved ar I → preserved ar J →
      A ≤ I → I ≤ B → C ≤ J → J ≤ D → rk B - rk I = rk J - rk C → J = C) :
    HomZero ar A B C D := by
  intro X hA hB hδ
  let I : Packet ι n L := fun v => B v ⊓ (C v).comap (X v).mulVecLin
  let J : Packet ι n L := fun v => C v ⊔ (B v).map (X v).mulVecLin
  have comm (b : ArmArrow ι n) (x) (hx : x ∈ B (armSource b)) :
      X (armTarget b) *ᵥ (matrixOf ar b *ᵥ x) -
        matrixOf ar b *ᵥ (X (armSource b) *ᵥ x) ∈ C (armTarget b) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec]
    exact hδ b x hx
  have hi : preserved ar I := by
    intro b x hx
    refine ⟨hb b x hx.1, ?_⟩
    have hy := (C _).add_mem (comm b x hx.1) (hc b _ hx.2)
    rw [mulVecLin_apply, sub_add_cancel] at hy
    exact hy
  have hj : preserved ar J := by
    intro b z hz
    obtain ⟨y,hy,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mulVec_add, mulVecLin_apply]
    refine (J _).add_mem (Submodule.mem_sup_left (hc b y hy)) ?_
    have e := (J (armTarget b)).sub_mem
      (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_,hb b x hx,rfl⟩))
      (Submodule.mem_sup_left (comm b x hx))
    rw [mulVecLin_apply, sub_sub_cancel] at e
    exact e
  have ai : A ≤ I := fun v x hx => ⟨ab v hx,hA v x hx⟩
  have jd : J ≤ D := by
    intro v
    refine sup_le (cd v) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact hB v x hx
  have he := kill I J hi hj ai (fun _ => inf_le_left) (fun _ => le_sup_left) jd
    (funext fun v => dim_image (X v).mulVecLin (B v) (C v))
  intro v x hx
  rw [← he]
  exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_,hx,rfl⟩)

section Blocks

variable {α : Type} (s t : α → ArmVertex ι n)

/-- Families carrying B into C, which represent zero on subquotients. -/
private def trivialMaps (B C : Packet ι n L) :
    Submodule L (∀ i, Matrix (Fin (armDim (t i))) (Fin (armDim (s i))) L) :=
  Submodule.pi Set.univ (fun i => stable (B (s i)) (C (t i)))

/-- Ambient representatives for all maps B/A → D/C along a vertex or arrow family. -/
private def maps (A B C D : Packet ι n L) :
    Submodule L (∀ i, Matrix (Fin (armDim (t i))) (Fin (armDim (s i))) L) :=
  Submodule.pi Set.univ (fun i => stable (A (s i)) (C (t i)) ⊓ stable (B (s i)) (D (t i)))

private theorem trivial_le_maps (ab : A ≤ B) (cd : C ≤ D) :
    trivialMaps s t B C ≤ maps s t A B C D :=
  fun _ hx i hi => ⟨fun x h => hx i hi x (ab _ h),fun x h => cd _ (hx i hi x h)⟩

/-- Imposing both inclusion conditions and dividing out the trivial maps
leaves exactly the expected number of entries. -/
private theorem dim_maps [Fintype α] (ab : A ≤ B) (cd : C ≤ D) :
    (finrank L (maps s t A B C D) : ℤ) - finrank L (trivialMaps s t B C) =
      ∑ i, (rk B - rk A) (s i) * (rk D - rk C) (t i) := by
  rw [← sub_sub_sub_cancel_left _ _
    (finrank L (∀ i, Matrix (Fin (armDim (t i))) (Fin (armDim (s i))) L) : ℤ),
    maps, trivialMaps, pi_codimension, pi_codimension, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [stable_rank, stable_inf_rank, inf_of_le_left (ab _), sup_of_le_right (cd _)]
  simp only [Pi.sub_apply, rk]
  ring

end Blocks

variable [Fintype ι]

/-- The Euler pairing is the dimension of the kernel minus the dimension
of the cokernel. The two vanishing conditions are expressed on ambient
matrices, with no genericity hypotheses on the arrows. -/
theorem differential_dimensions (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D) :
    ∃ h k : ℤ, 0 ≤ h ∧ 0 ≤ k ∧ euler (rk B - rk A) (rk D - rk C) = h - k ∧
      (HomZero ar A B C D ↔ h = 0) ∧ (Solves ar A B C D ↔ k = 0) := by
  have h := defects (delta ar) (trivialMaps id id B C) (maps id id A B C D)
    (trivialMaps armSource armTarget B C) (maps armSource armTarget A B C D)
    (trivial_le_maps _ _ ab cd) (trivial_le_maps _ _ ab cd)
    (fun X hx b _ => preserves_change hb hc X (fun v => hx v (Set.mem_univ v)) b)
    (fun X hx b _ =>
      ⟨preserves_change ha hc X (fun v => (hx v (Set.mem_univ v)).1) b,
        preserves_change hb hd X (fun v => (hx v (Set.mem_univ v)).2) b⟩)
  erw [dim_maps (α := ArmVertex ι n) id id ab cd, dim_maps armSource armTarget ab cd] at h
  simp only [maps, trivialMaps, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    Submodule.mem_inf, forall_and, and_imp, and_assoc] at h
  exact h

theorem euler_nonpos_of_homZero (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D)
    (hz : HomZero ar A B C D) :
    euler (rk B - rk A) (rk D - rk C) ≤ 0 := by
  obtain ⟨h,k,_,hk,e,z,_⟩ := differential_dimensions ha hb hc hd ab cd
  rw [e,z.mp hz]
  exact sub_nonpos.mpr hk

theorem euler_nonpos (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D)
    (kill : ∀ I J : Packet ι n L, preserved ar I → preserved ar J →
      A ≤ I → I ≤ B → C ≤ J → J ≤ D → rk B - rk I = rk J - rk C → J = C) :
    euler (rk B - rk A) (rk D - rk C) ≤ 0 :=
  euler_nonpos_of_homZero ha hb hc hd ab cd (homZero_of_ranks hb hc ab cd kill)

theorem euler_nonneg_of_solve (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D)
    (hs : Solves ar A B C D) :
    0 ≤ euler (rk B - rk A) (rk D - rk C) := by
  obtain ⟨h,k,hh,_,e,_,s⟩ := differential_dimensions ha hb hc hd ab cd
  rw [e,s.mp hs,sub_zero]
  exact hh

theorem solve_of_homZero (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D)
    (hz : HomZero ar A B C D) (he : euler (rk B - rk A) (rk D - rk C) = 0) :
    Solves ar A B C D := by
  obtain ⟨h,k,_,_,e,z,s⟩ := differential_dimensions ha hb hc hd ab cd
  exact s.mpr ((sub_eq_zero.mp (e.symm.trans he)).symm.trans (z.mp hz))

theorem homZero_of_solve (ha : preserved ar A) (hb : preserved ar B)
    (hc : preserved ar C) (hd : preserved ar D) (ab : A ≤ B) (cd : C ≤ D)
    (hs : Solves ar A B C D) (he : euler (rk B - rk A) (rk D - rk C) = 0) :
    HomZero ar A B C D := by
  obtain ⟨h,k,_,_,e,z,s⟩ := differential_dimensions ha hb hc hd ab cd
  exact z.mpr ((sub_eq_zero.mp (e.symm.trans he)).trans (s.mp hs))

end ThreePlane.Exchange
