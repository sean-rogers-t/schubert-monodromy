module

public import ThreeGlobal.BranchCoreInertia
public import ThreeGlobal.ExchangeWreathRankData
import all ThreeGlobal.BranchCoreNormalize

/-!
# Flatness in two ranks and the orientation of inertia at a quotient

When a sheet is distinguished from its mate by the marked packet, the
flat mixed branch compares the same ends as in the two individual
problems. All comparisons are made on a common system of first derivatives.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine
open Branch Wreath Equiv
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}


namespace Branch.Duo

variable {U V : Fiber ar t} [Fintype ι]

/-- Four differences divided by one common entry. At least one of their
reductions is nonzero. -/
private theorem normalize_four (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (b : Duo f j ρ U) (c : Duo f j ρ V) (p : Problem K ar r) (q : Problem K ar t)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (mx : action K ar r f X ≠ X) :
    ∃ u : R, u ≠ 0 ∧ ∃ (A : d.Normalized u) (B : e.Normalized u)
      (C : b.Normalized u) (D : c.Normalized u),
      A.vel ≠ 0 ∨ B.vel ≠ 0 ∨ C.vel ≠ 0 ∨ D.vel ≠ 0 := by
  let α := Σ v : ArmVertex ι n, Fin (armDim v) × Fin (armDim v)
  let I := (α ⊕ α) ⊕ (α ⊕ α)
  let a : I → R := Sum.elim
    (Sum.elim (fun i => d.diff i.1 i.2.1 i.2.2) (fun i => e.diff i.1 i.2.1 i.2.2))
    (Sum.elim (fun i => b.diff i.1 i.2.1 i.2.2) (fun i => c.diff i.1 i.2.1 i.2.2))
  have alg : ∀ z, IsAlgebraic (coordField K (entries ar)) (j (a z)) := by
    rintro ((i|i)|(i|i))
    · exact d.diff_alg p _ _ _
    · exact e.diff_alg p _ _ _
    · exact b.diff_alg q _ _ _
    exact c.diff_alg q _ _ _
  obtain ⟨v,i,k,h⟩ := d.diff_ne mx
  obtain ⟨u,hu,w,hw,y,one⟩ := divide j hj hc a alg ⟨.inl (.inl ⟨v,i,k⟩),h⟩
  let A : d.Normalized u := ⟨fun v => Matrix.of fun i k => w (.inl (.inl ⟨v,i,k⟩)),
    fun v => Matrix.ext fun i k => hw (.inl (.inl ⟨v,i,k⟩))⟩
  let B : e.Normalized u := ⟨fun v => Matrix.of fun i k => w (.inl (.inr ⟨v,i,k⟩)),
    fun v => Matrix.ext fun i k => hw (.inl (.inr ⟨v,i,k⟩))⟩
  let C : b.Normalized u := ⟨fun v => Matrix.of fun i k => w (.inr (.inl ⟨v,i,k⟩)),
    fun v => Matrix.ext fun i k => hw (.inr (.inl ⟨v,i,k⟩))⟩
  let D : c.Normalized u := ⟨fun v => Matrix.of fun i k => w (.inr (.inr ⟨v,i,k⟩)),
    fun v => Matrix.ext fun i k => hw (.inr (.inr ⟨v,i,k⟩))⟩
  refine ⟨u,hu,A,B,C,D,?_⟩
  by_contra! nz
  have err : ρ (w y) = 0 := by
    rcases y with ((⟨v,i,k⟩|⟨v,i,k⟩)|(⟨v,i,k⟩|⟨v,i,k⟩))
    · exact congrFun (congrFun (congrFun nz.1 v) i) k
    · exact congrFun (congrFun (congrFun nz.2.1 v) i) k
    · exact congrFun (congrFun (congrFun nz.2.2.1 v) i) k
    exact congrFun (congrFun (congrFun nz.2.2.2 v) i) k
  rw [one,map_one] at err
  exact one_ne_zero err

omit [Fintype ι] in
private theorem cancel_cycle [CharZero E]
    {M : Type} [AddCommGroup M] [Module E M] {W : Submodule E M}
    {A B C D : M} (ab : A - B ∈ W) (ac : A - C ∈ W) (bd : B - D ∈ W)
    (cd : -C - D ∈ W) : A ∈ W ∧ B ∈ W ∧ C ∈ W ∧ D ∈ W := by
  have eq : (2 : E) • A ∈ W := by
    convert W.sub_mem (W.add_mem (W.add_mem ab bd) ac) cd using 1
    rw [two_smul]
    abel
  have ha : A ∈ W := (W.smul_mem_iff (by norm_num : (2 : E) ≠ 0)).mp eq
  have hb := (W.sub_mem_iff_right ha).mp ab
  exact ⟨ha,hb,(W.sub_mem_iff_right ha).mp ac,(W.sub_mem_iff_right hb).mp bd⟩

variable [IsDomain R] [IsLocalHom ρ] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

omit [IsLocalHom ρ] in
/-- Bounds and detection of nonzero velocities in the common quotient. -/
private theorem core_test (d : Duo f j ρ X) (p : Problem K ar r) (mx : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    {P I S : Packet ι n E} (hp : preserved a P) (cp : attained a P ≠ ⊤)
    (k : Core a (attained a P) I S) {u : R} (hu : u ≠ 0) (A : d.Normalized u) :
    I ≤ d.special ∧ d.special ≤ S ∧
      (A.vel ≠ 0 → A.vel ∉ linearSystem I S) := by
  obtain ⟨h,c,fold⟩ := d.fold p mx hj i x ex ey ht
  have eq : attained a d.special = attained a P :=
    le_antisymm (common_image ht h.keep hp c) (common_image ht hp h.keep cp)
  obtain ⟨lo,hi⟩ := k.bounds h.keep eq
  exact ⟨lo,hi,fun ne =>
    k.nonzero_all ht h eq fold _ (A.tangent hu hj x ex ey) (A.nontrivial hu ne)⟩

/-- Three flat comparisons in a square of two ranks force the orientation
of the fourth. -/
theorem no_odd_square (d : Duo f j ρ X) (e : Duo f j ρ Y)
    (b : Duo f j ρ U) (c : Duo f j ρ V) (p : Problem K ar r) (q : Problem K ar t)
    (hj : Function.Injective j) (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (it : Function.Involutive (action K ar t f))
    (mx : action K ar r f X ≠ X) (my : action K ar r f Y ≠ Y)
    (mu : action K ar t f U ≠ U) (mv : action K ar t f V ≠ V)
    (de : Flat d e) (db : Flat d b) (ec : Flat e c) (bc : Flat (b.rev it) c) :
    False := by
  have : CharZero E := Algebra.charZero_of_charZero K E
  obtain ⟨u,hu,A,B,C,D,nz⟩ := normalize_four d e b c p q hj hc mx
  obtain ⟨h,k,_⟩ := d.fold p mx hj i x ex ey ht
  obtain ⟨I,S,g⟩ := core_exists a (attained a d.special)
  obtain ⟨la,ha,na⟩ := d.core_test p mx hj i x ex ey ht h.keep k g hu A
  obtain ⟨lb,hb,nb⟩ := e.core_test p my hj i x ex ey ht h.keep k g hu B
  obtain ⟨lc,hc',nc⟩ := b.core_test q mu hj i x ex ey ht h.keep k g hu C
  obtain ⟨ld,hd,nd⟩ := c.core_test q mv hj i x ex ey ht h.keep k g hu D
  have ab := de.agree hj hu A B (le_inf la lb) (sup_le ha hb)
  have ac := db.agree hj hu A C (le_inf la lc) (sup_le ha hc')
  have bd := ec.agree hj hu B D (le_inf lb ld) (sup_le hb hd)
  have cd := bc.agree hj hu (C.rev it) D (I := I) (S := S)
    (by rw [rev_special]; exact le_inf lc ld)
    (by rw [rev_special]; exact sup_le hc' hd)
  rw [Normalized.rev_vel] at cd
  obtain ⟨a0,b0,c0,d0⟩ := cancel_cycle ab ac bd cd
  rcases nz with n|n|n|n
  · exact na n a0
  · exact nb n b0
  · exact nc n c0
  exact nd n d0

end Branch.Duo

end ThreePlane.Exchange
