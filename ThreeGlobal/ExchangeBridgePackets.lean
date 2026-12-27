module

public import ThreeGlobal.ExchangeBase
public import ThreeGlobal.ProfileFree

/-!
# The flag fiber as a set of subrepresentations

Over independent flag coordinates, every solution has exactly one chain
of the prescribed dimensions above it on each arm. Reading the central
space therefore gives a bijection, including for empty problems.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place ThreePlane.Pair
open ThreePlane.Profile Schubert.Descent

variable {K L E ι : Type} [Field K] [Field L] [Field E] {n k m : ℕ} {a : ι → Fin k → ℕ}

section Chains

variable {h : ι → Fin (n + 1) → ℕ} {ar : ι → Arrows n L} {H : Packet ι n L}

private theorem good_at [IsAlgClosed L] (hr : rk H = ranks h k) (v : ArmVertex ι n) :
    Good (armRank h k v) (H v) := by
  have hd : finrank L (H v) = armRank h k v := Int.ofNat_inj.mp (congrFun hr v)
  have le := (H v).finrank_le
  rw [hd,finrank_pi,Fintype.card_fin] at le
  have size := (Nat.add_sub_of_le le).symm
  obtain ⟨p,hp⟩ := (Grass.raw_iff L size (H v)).mpr
    ⟨(H v).exists_isCompl,fun f => by rw [fiber_self]; exact hd⟩
  rw [← hp]
  exact good_raw size p

/-- Restrict a packet with prescribed rank to one arm. -/
private def packet_chain [IsAlgClosed L] (hp : preserved ar H) (hr : rk H = ranks h k) (i : ι) :
    Chain (h i) (ar i) (H none) where
  W j := H (some (i,j))
  good j := good_at hr (some (i,j))
  step j := hp (i,some j)
  terminal := hp (i,none)

private theorem chain_agree {U V : Submodule L (Fin n → L)} {i : ι}
    (e : U = V) (hs : Subsingleton (Chain (h i) (ar i) U))
    (c : Chain (h i) (ar i) U) (d : Chain (h i) (ar i) V) : c.W = d.W := by
  subst V
  rw [hs.elim c d]

theorem rank_left (z : ChainPair h k L) : rk z.leftAt = ranks h k :=
  funext fun v => congrArg Nat.cast (finrank_of_good (z.good_leftAt v))

theorem rank_right (z : ChainPair h k L) : rk z.rightAt = ranks h k :=
  funext fun v => congrArg Nat.cast (finrank_of_good (z.good_rightAt v))

end Chains

section Conjugate

variable [Algebra K L] {ar : ι → Arrows n L} {H : Packet ι n L}

/-- Automorphisms fixing the arrow entries send subrepresentations to
subrepresentations. -/
theorem preserved_conjugate (τ : L ≃ₐ[K] L)
    (ht : ∀ t, τ (entries ar t) = entries ar t) (hp : preserved ar H) :
    preserved ar (fun v => conjugatePlane τ (H v)) := by
  intro b
  have hm : (matrixOf ar b).map τ.toAlgHom.toRingHom = matrixOf ar b :=
    Matrix.ext fun i j => ht ⟨b,i,j⟩
  dsimp only
  rw [conjugatePlane_eq_fieldImage, conjugatePlane_eq_fieldImage]
  have h := Carries.extend (hp b) τ.toAlgHom.toRingHom
  rw [hm] at h
  exact h

theorem rk_conjugate (τ : L ≃ₐ[K] L) (H : Packet ι n L) :
    rk (fun v => conjugatePlane τ (H v)) = rk H :=
  funext fun v => congrArg Nat.cast (conjugatePlane_finrank τ (H v))

end Conjugate

section Center

variable [Fintype ι] [IsAlgClosed L] {x : ↥(strictIndices ι n) → L}
    {Z : Bases ι n L} {H P : Packet ι n L}

theorem packet_center (s : Shape a n m)
    (hp : preserved (arms x Z) H) (hr : rk H = ranks (heights s) k) :
    Solution (cellFrame (cellOver L x)) a m (H none) :=
  chain_solution s rfl (good_at hr none) (packet_chain hp hr)

variable [Algebra K L] [CharZero K]

/-- Independent flag coordinates ensure each chain is the unique
lift of its central plane. -/
theorem packet_ext_center (s : Shape a n m) (hi : AlgebraicIndependent K x)
    (hh : preserved (arms x Z) H) (hp : preserved (arms x Z) P)
    (rh : rk H = ranks (heights s) k) (rp : rk P = ranks (heights s) k)
    (e : H none = P none) : H = P := by
  obtain ⟨p,he,hc⟩ := plane_at_flags (K := K) s ⟨H none,packet_center s hh rh⟩
  have ex := independent_exact s hi p hc
  rw [he] at ex
  funext v
  rcases v with _ | ⟨i,j⟩
  · exact e
  have hs := arms_unique (w := AlgHom.id K L) s ex Z rfl (good_at rh none) (extend_id _) i
  exact congrFun (chain_agree e hs (packet_chain hh rh i) (packet_chain hp rp i)) j

/-- Lifting a solution gives an equivalence, with inverse reading
the central space. -/
theorem packet_equiv (s : Shape a n m) (hi : AlgebraicIndependent K x) (Z : Bases ι n L) :
    ∃ e : ↥(solutions (cellFrame (cellOver L x)) a m) ≃
        {H : Packet ι n L // preserved (arms x Z) H ∧ rk H = ranks (heights s) k},
      (∀ P, (e P).val none = P.val) ∧
      ∀ P Q, rk ((e P).val ⊓ (e Q).val) =
        asInt (expandMarks s (ordinary (cellFrame (cellOver L x)) a m P.val Q.val)) := by
  let c : {H : Packet ι n L // preserved (arms x Z) H ∧ rk H = ranks (heights s) k} →
      ↥(solutions (cellFrame (cellOver L x)) a m) :=
    fun H => ⟨_,packet_center s H.property.1 H.property.2⟩
  have hc : Function.Bijective c := by
    constructor
    · intro H P e
      exact Subtype.ext (packet_ext_center s hi H.property.1 P.property.1
        H.property.2 P.property.2 (congrArg Subtype.val e))
    intro P
    obtain ⟨z,ha,hp,_,_⟩ := make_pair s hi Z P P
    exact ⟨⟨z.leftAt,ha ▸ left_preserved z,rank_left z⟩,Subtype.ext hp⟩
  let e := (Equiv.ofBijective c hc).symm
  have ec (P) : (e P).val none = P.val := congrArg Subtype.val (e.symm_apply_apply P)
  refine ⟨e,ec,?_⟩
  intro P Q
  obtain ⟨z,ha,hp,hq,he⟩ := make_pair s hi Z P Q
  have hl : (e P).val = z.leftAt := packet_ext_center s hi (e P).property.1
    (ha ▸ left_preserved z) (e P).property.2 (rank_left z) ((ec P).trans hp.symm)
  have hr : (e Q).val = z.rightAt := packet_ext_center s hi (e Q).property.1
    (ha ▸ right_preserved z) (e Q).property.2 (rank_right z) ((ec Q).trans hq.symm)
  rw [hl,hr,← he]
  rfl

end Center

end ThreePlane.Exchange
