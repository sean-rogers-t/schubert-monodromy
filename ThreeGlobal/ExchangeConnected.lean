module

public import ThreeGlobal.ExchangeObstruction
public import ThreeGlobal.BlockChain

/-!
# Arithmetic recognition of a connected nearest graph

A proper invariant partition can contain every nearest pair exactly
when the nearest graph is disconnected.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open ThreePlane.Blocks ThreePlane.Cover ThreePlane.Place ThreePlane.Bridge ThreePlane.Frame

theorem whole_action (K : Type) [Field K] [Algebra K L]
    (P : Fiber ar r) (all : ∀ X Y : Fiber ar r, Path b X Y) :
    ∃ e, SameAction (action K ar r) (partAction K b P) e ∧ ∀ X, (e X).val = X := by
  let e : Fiber ar r ≃ Part b P := ⟨fun X => ⟨X,all P X⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact ⟨e,⟨fun g => ⟨⟨g,all P _⟩,fun _ => rfl⟩,
    fun g => ⟨g.val,fun _ => rfl⟩⟩,fun _ => rfl⟩

variable {k m : ℕ} {a : ι → Fin k → ℕ} [Fintype ι]

/-- The second largest attainable central intersection size. -/
def NextCenter (s : Shape a n m) (c : ℕ) : Prop :=
  c ∈ centers s ∧ c < k ∧ ∀ z ∈ centers s, z < k → z ≤ c

/-- All invariant equivalences containing nearest pairs are indiscrete. -/
def Uncut (s : Shape a n m) : Prop :=
  ∀ c, NextCenter s c → ∀ T, Admissible s T → c ∈ T → T = centers s

variable [CharZero K] {s : Shape a n m} {c : ℕ}

omit [CharZero K] in
theorem PacketBridge.central (u : PacketBridge K s ar) (A B : Points K ι n m a) :
    shift (u.equiv A).val (u.equiv B).val none = (k : ℤ) - (profile A B).1 := by
  rw [shift,Pi.sub_apply,(u.equiv A).property.2,u.center]
  rfl

theorem PacketBridge.next (u : PacketBridge K s ar)
    (mn : Minimum ar (ranks (heights s) k) b) :
    ∃ c, NextCenter s c ∧ (k : ℤ) - c = b none := by
  obtain ⟨X,Y,h⟩ := mn.attains
  obtain ⟨A,rfl⟩ := u.equiv.surjective X
  obtain ⟨B,rfl⟩ := u.equiv.surjective Y
  have e := (u.central A B).symm.trans (congrFun h none)
  refine ⟨_,⟨(centers_iff K s _).mpr ⟨A,B,rfl⟩,?_,?_⟩,e⟩
  · have := mn.pos
    omega
  intro z hz lt
  obtain ⟨P,Q,rfl⟩ := (centers_iff K s z).mp hz
  have ne := u.equiv.injective.ne (mt (first_eq_iff P Q).mpr lt.ne)
  have bound := mn.least _ _ ne
  rw [u.central] at bound
  omega

variable [IsAlgClosed L]

theorem PacketBridge.edge (u : PacketBridge K s ar)
    (q : Problem K ar (ranks (heights s) k))
    (mn : Minimum ar (ranks (heights s) k) b)
    (ec : (k : ℤ) - c = b none) (A B : Points K ι n m a) :
    Edge b (u.equiv A) (u.equiv B) ↔ (profile A B).1 = c := by
  constructor
  · intro he
    have eq := (u.central A B).symm.trans (congrFun he none)
    omega
  intro e
  apply mn.center q
  rw [u.central,e,ec]

theorem PacketBridge.connected_iff (u : PacketBridge K s ar)
    (q : Problem K ar (ranks (heights s) k))
    (mn : Minimum ar (ranks (heights s) k) b) :
    Uncut s ↔ ∀ X Y : Fiber ar (ranks (heights s) k), Path b X Y := by
  obtain ⟨c,hc,ec⟩ := u.next mn
  constructor
  · let B : Setoid (Points K ι n m a) :=
      ⟨fun X Y => Path b (u.equiv X) (u.equiv Y),
        fun _ => .refl,fun h => path_symm h,fun h g => h.trans g⟩
    have inv : Invariant B := by
      intro σ X Y h
      obtain ⟨g,hg⟩ := u.same.forward σ
      change Path b _ _
      rw [hg,hg]
      exact path_move g h
    obtain ⟨A,D,ed⟩ := (centers_iff K s c).mp hc.1
    have adm := encoded_admissible s ⟨A.val,A.property⟩ inv
    intro h X Y
    have eq := h c hc _ adm ⟨A,D,ReflTransGen.single ((u.edge q mn ec A D).mpr ed),ed⟩
    obtain ⟨P,rfl⟩ := u.equiv.surjective X
    obtain ⟨Q,rfl⟩ := u.equiv.surjective Y
    apply (encoded_iff s inv P Q).mp
    rw [eq]
    exact (centers_iff K s _).mpr ⟨P,Q,rfl⟩
  intro all t ht T hT mem
  have ct : t = c := le_antisymm (hc.2.2 t ht.1 ht.2.1) (ht.2.2 c hc.1 hc.2.1)
  subst t
  have step (X Y : Fiber ar (ranks (heights s) k)) (h : Path b X Y) :
      (profile (u.equiv.symm X) (u.equiv.symm Y)).1 ∈ T := by
    induction h with
    | refl => rw [(first_eq_iff _ _).mpr rfl]; exact hT.2.1
    | tail h e ih =>
      apply (triple_test K s hT.1 hT.2.1).mp hT _ _ _ ih
      rw [(u.edge q mn ec _ _).mp (by simpa using e)]
      exact mem
  apply Set.Subset.antisymm hT.1
  intro z hz
  obtain ⟨A,D,rfl⟩ := (centers_iff K s z).mp hz
  simpa using step _ _ (all (u.equiv A) (u.equiv D))

variable [IsAlgClosed K]

/- The middle case is allowed when the nearest graph is connected. -/
omit [IsAlgClosed L] in
theorem Uncut.nonsymmetric (h : Uncut s) (nt : ¬ Twice (geometricAction K n m a)) :
    ∃ Λ : Type, ∃ _ : Fintype Λ, ∃ j c, 2 ≤ j ∧ 2*j ≤ Fintype.card Λ ∧ NextCenter s c ∧
      ∃ e : Points K ι n m a ≃ Subsets Λ j,
        SameAction (geometricAction K n m a) (subsetAction Λ j) e ∧
        ∀ U V, (profile U V).1 = c ↔ Adj (e U).val (e V).val := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have nt' := mt u.same.symm.twice nt
  have hn : Nontrivial (Fiber ar (ranks (heights s) k)) := by
    by_contra h
    let := not_nontrivial_iff_subsingleton.mp h
    exact nt' (fun X Y _ _ ne _ => (ne (Subsingleton.elim _ _)).elim)
  obtain ⟨b,mn⟩ := q.minimum
  obtain ⟨P,_,_⟩ := mn.attains
  have all := (u.connected_iff q mn).mp h
  obtain ⟨p,sp,ep⟩ := whole_action K P all
  have nc : Missing b P := Classical.byContradiction fun cn =>
    nt' (sp.symm.twice (q.clique_twice cn))
  obtain ⟨Λ,_,j,l,w,e,act,near⟩ := q.component mn nc
  obtain ⟨c,hc,ec⟩ := u.next mn
  refine ⟨Λ,inferInstance,j,c,l,w,hc,_,(u.same.trans sp).trans act,fun U V => ?_⟩
  rw [← u.edge q mn ec]
  exact (show Edge b (u.equiv U) (u.equiv V) ↔ Near (p (u.equiv U)) (p (u.equiv V))
    from by rw [Near,ep,ep]).trans (near _ _)

end ThreePlane.Exchange
