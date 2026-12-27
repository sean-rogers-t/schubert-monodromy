module

public import ThreeGlobal.ExchangeRank
public import ThreeGlobal.ExchangeHom

/-!
# Uniqueness from the intersection and sum

For R = H + T and I = H ∩ T, a projection R/I → H/I with kernel T/I
can be represented by ambient matrices. The difference of two such
projections is a morphism R/H → H/I. Vanishing of this Hom space gives
uniqueness, and vanishing for T → ambient/T already suffices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ} {ar : ι → Arrows n L}
    {H T V I R : Packet ι n L}

/-- Choose vertexwise projections modulo the intersection. Decompose
the identity into a map vanishing on H and a map taking T into H ∩ T. -/
theorem vertex_projections (H T : Packet ι n L) :
    ∃ P : Changes ι n L, (∀ v, ∀ x ∈ H v, P v *ᵥ x = x) ∧
      (∀ v, P v ∈ stable (T v) ((H ⊓ T) v)) ∧
      ∀ v, P v ∈ stable ((H ⊔ T) v) (H v) := by
  have h (v : ArmVertex ι n) :
      ∃ p : Matrix (Fin (armDim v)) (Fin (armDim v)) L,
        (∀ x ∈ H v, p *ᵥ x = x) ∧ p ∈ stable (T v) ((H ⊓ T) v) := by
    have hid : (1 : Matrix (Fin (armDim v)) (Fin (armDim v)) L) ∈
        stable (H v) ⊥ ⊔ stable (T v) ((H ⊓ T) v) := by
      rw [stable_sup, bot_sup_eq]
      intro x hx
      rwa [one_mulVec]
    obtain ⟨q,hq,p,hp,e⟩ := Submodule.mem_sup.mp hid
    refine ⟨p,?_,hp⟩
    intro x hx
    have he := congrArg (fun m => m *ᵥ x) e
    rwa [add_mulVec, show q *ᵥ x = 0 from hq x hx, zero_add, one_mulVec] at he
  choose P hP hT using h
  refine ⟨P,hP,hT,?_⟩
  intro v x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add,hP _ _ hy]
  exact (H v).add_mem hy (hT v z hz).1

/-- If H and T are preserved then the projection commutes with
the arrows modulo the intersection. -/
theorem projection_commutes (hH : preserved ar H) (hT : preserved ar T)
    (P : Changes ι n L) (hP : ∀ v, ∀ x ∈ H v, P v *ᵥ x = x)
    (hp : ∀ v, P v ∈ stable (T v) ((H ⊓ T) v)) :
    ∀ b, deltaAt ar P b ∈ stable ((H ⊔ T) (armSource b)) ((H ⊓ T) (armTarget b)) := by
  intro b x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have hy' : deltaAt ar P b *ᵥ y = 0 := by
    rw [deltaAt, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hP _ _ (hH b y hy), hP _ _ hy, sub_self]
  rw [mulVec_add, hy', zero_add]
  exact preserves_change hT (hH.inf hT) P hp b z hz

/-- Vanishing on T → ambient/T forces vanishing on (H + T)/H → H/(H ∩ T). -/
theorem homZero_of_cuts (H : Packet ι n L) (rigid : HomZero ar ⊥ T T ⊤) :
    HomZero ar H (H ⊔ T) (H ⊓ T) H := by
  intro X hA hB hδ
  have ht : ∀ v, X v ∈ stable (T v) (T v) := by
    apply rigid X
    · intro v x hx
      change x = 0 at hx
      rw [hx, mulVec_zero]
      exact Submodule.zero_mem _
    · exact fun _ _ _ => Submodule.mem_top
    exact fun b x hx => (hδ b x (Submodule.mem_sup_right hx)).2
  intro v x hx
  refine ⟨hB v x hx,?_⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add]
  exact (T v).add_mem (hA v y hy).2 (ht v z hz)

/-- Two relative complements coincide if there are no nonzero
morphisms from the common quotient to the common subobject. -/
theorem split_subsingleton (hH : preserved ar H) (hT : preserved ar T)
    (hV : preserved ar V) (hz : HomZero ar H R I H)
    (ti : H ⊓ T = I) (tr : H ⊔ T = R) (vi : H ⊓ V = I) (vr : H ⊔ V = R) :
    V = T := by
  obtain ⟨P,hP,pt,pr⟩ := vertex_projections H T
  obtain ⟨Q,hQ,qv,qr⟩ := vertex_projections H V
  have dp := projection_commutes hH hT P hP pt
  have dq := projection_commutes hH hV Q hQ qv
  rw [ti] at pt dp
  rw [tr] at pr dp
  rw [vi] at qv dq
  rw [vr] at qr dq
  have pq : ∀ v, (P - Q) v ∈ stable (R v) (I v) := by
    apply hz (P - Q)
    · intro v x hx
      rw [Pi.sub_apply, sub_mulVec, hP _ _ hx, hQ _ _ hx, sub_self]
      exact Submodule.zero_mem _
    · exact fun v => Submodule.sub_mem _ (pr v) (qr v)
    intro b
    change delta ar (P - Q) b ∈ _
    rw [map_sub, Pi.sub_apply]
    exact Submodule.sub_mem _ (dp b) (dq b)
  have tv : rk T = rk V := by
    have ht := rk_mod H T
    have hv := rk_mod H V
    rw [ti,tr] at ht
    rw [vi,vr] at hv
    exact add_left_cancel (ht.symm.trans hv)
  apply eq_of_rk_le _ tv.le
  intro v x hx
  have hr : x ∈ R v := by rw [← vr]; exact Submodule.mem_sup_right hx
  have hp : P v *ᵥ x ∈ I v := by
    have he := (I v).add_mem (pq v x hr) (qv v x hx)
    rwa [Pi.sub_apply, sub_mulVec, sub_add_cancel] at he
  rw [← tr] at hr
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hr
  rw [mulVec_add, hP _ _ hy] at hp
  have hy' := (I v).sub_mem hp (pt v z hz)
  rw [add_sub_cancel_right, ← ti] at hy'
  exact (T v).add_mem hy'.2 hz

/-- Rigidity of T determines it from its two cuts with any preserved H. -/
theorem determined_by_cuts (hH : preserved ar H) (hT : preserved ar T)
    (hV : preserved ar V) (rigid : HomZero ar ⊥ T T ⊤)
    (hi : H ⊓ T = H ⊓ V) (hs : H ⊔ T = H ⊔ V) : V = T :=
  split_subsingleton hH hT hV (homZero_of_cuts H rigid) rfl rfl hi.symm hs.symm

end ThreePlane.Exchange
