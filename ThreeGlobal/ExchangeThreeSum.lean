module

public import ThreeGlobal.ExchangeThreeSplit

/-!
# Gluing one matrix constraint to a pair of constraints

The common equations consist of the overlap with each restriction
and with their sum and intersection. Matching each overlap in turn
suffices, including for a nondistributive triple of subspaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L : Type} [Field L] {m n : ℕ}
  {A B C S T Z : Submodule L (Fin n → L)} {U V W : Submodule L (Fin m → L)}
  {M : Matrix (Fin m) (Fin n) L}

def overlap (A B C : Submodule L (Fin n → L)) (U V W : Submodule L (Fin m → L)) :=
  ((stable ((A ⊔ B) ⊓ C) ((U ⊔ V) ⊔ W) ⊓ stable (A ⊓ C) (U ⊔ W)) ⊓
    stable (B ⊓ C) (V ⊔ W)) ⊓ stable ((A ⊓ B) ⊓ C) ((U ⊓ V) ⊔ W)

theorem overlap_le :
    (stable A U ⊓ stable B V) ⊔ stable C W ≤ overlap A B C U V W := by
  have h : stable A U ⊓ stable B V ≤ stable (A ⊔ B) (U ⊔ V) := by
    intro N hn x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    exact Submodule.add_mem_sup (hn.1 y hy) (hn.2 z hz)
  have k : stable A U ⊓ stable B V ≤ stable (A ⊓ B) (U ⊓ V) :=
    fun _ hn x hx => ⟨hn.1 x hx.1,hn.2 x hx.2⟩
  unfold overlap
  rw [← stable_sup,← stable_sup,← stable_sup,← stable_sup]
  exact le_inf (le_inf (le_inf (sup_le_sup h le_rfl)
    (sup_le_sup inf_le_left le_rfl)) (sup_le_sup inf_le_right le_rfl))
    (sup_le_sup k le_rfl)

private theorem agree_first (h : M ∈ overlap A B C U V W) :
    ∃ N ∈ stable A U ⊓ stable B V ⊔ stable C W, M-N ∈ stable ((A ⊓ B) ⊓ C) ⊥ := by
  obtain ⟨X,hx,_,Y,hy,_,s⟩ := lift_two h.2 (T := ⊥) (Z := ⊥) (by
    simp only [inf_bot_eq,sup_idem]
    intro x he
    rw [show x = 0 from he,mulVec_zero]
    exact Submodule.zero_mem _)
  exact ⟨X+Y,Submodule.add_mem_sup
    ⟨fun x _ => (hx x trivial).1,fun x _ => (hx x trivial).2⟩
    (fun x _ => hy x trivial),s⟩

private theorem agree_one (h : M ∈ stable (A ⊓ C) (U ⊔ W))
    (z : M ∈ stable ((A ⊓ B) ⊓ C) ⊥) :
    ∃ N ∈ stable A U ⊓ stable B V ⊔ stable C W,
      N ∈ stable B ⊥ ∧ M-N ∈ stable (A ⊓ C) ⊥ := by
  obtain ⟨X,hx,kx,Y,hy,ky,s⟩ := lift_two h (T := B) (Z := B) (by
    rw [sup_idem,inf_right_comm]
    exact z)
  refine ⟨X+Y,Submodule.add_mem_sup ⟨fun x _ => hx x trivial,?_⟩
    (fun x _ => hy x trivial),(stable B ⊥).add_mem kx ky,s⟩
  exact fun x h => (bot_le : (⊥ : Submodule L _) ≤ V) (kx x h)

private theorem agree_last (h : M ∈ overlap A B C U V W)
    (z : M ∈ stable (A ⊓ C) ⊥) (t : M ∈ stable (B ⊓ C) ⊥) :
    M ∈ stable A U ⊓ stable B V ⊔ stable C W := by
  let D := (A ⊓ C) ⊔ (B ⊓ C)
  have zd : M ∈ stable D ⊥ := by
    intro x hx
    obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    exact Submodule.add_mem _ (z y hy) (t w hw)
  obtain ⟨X,hx,kx,Y,hy,_,s⟩ := lift_two h.1.1.1 (T := D) (Z := D) (by
    rw [sup_idem]
    exact fun x he => zd x he.2)
  have xx : X ∈ stable ((A ⊔ B) ⊓ C) (U ⊔ V) := fun x _ => hx x trivial
  obtain ⟨R,hr,kr,Q,hq,kq,e⟩ := lift_two xx (T := B) (Z := A) (by
    have sub : (((A ⊔ B) ⊓ C) ⊓ B) ⊔ (((A ⊔ B) ⊓ C) ⊓ A) ≤ D :=
      sup_le ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans le_sup_right)
        ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans le_sup_left)
    exact fun x he => kx x (sub he))
  have join : M - (X+Y) + (X-(R+Q)) ∈ stable ((A ⊔ B) ⊓ C) ⊥ :=
    (stable _ ⊥).add_mem s e
  rw [show M - (X+Y) + (X-(R+Q)) = M - (R+Q+Y) by abel,
    ← sup_idem (⊥ : Submodule L (Fin m → L)),← stable_sup] at join
  obtain ⟨P,hp,D',hd,e'⟩ := Submodule.mem_sup.mp join
  have eq : M = (P + (R+Q)) + (D'+Y) := by rw [sub_eq_iff_eq_add.mp e'.symm]; abel
  rw [eq]
  refine Submodule.add_mem_sup ⟨?_,?_⟩ ?_
  · intro x a
    rw [add_mulVec,add_mulVec,show P *ᵥ x = 0 from hp x (Submodule.mem_sup_left a),
      show Q *ᵥ x = 0 from kq x a,zero_add,add_zero]
    exact hr x trivial
  · intro x b
    rw [add_mulVec,add_mulVec,show P *ᵥ x = 0 from hp x (Submodule.mem_sup_right b),
      show R *ᵥ x = 0 from kr x b,zero_add,zero_add]
    exact hq x trivial
  intro x c
  rw [add_mulVec,show D' *ᵥ x = 0 from hd x c,zero_add]
  exact hy x trivial

theorem stable_three :
    (stable A U ⊓ stable B V) ⊔ stable C W = overlap A B C U V W := by
  refine le_antisymm overlap_le ?_
  intro M h
  let R := stable A U ⊓ stable B V ⊔ stable C W
  obtain ⟨N,n,z⟩ := agree_first h
  have h' := (overlap A B C U V W).sub_mem h (overlap_le n)
  obtain ⟨P,p,_,x⟩ := agree_one (V := V) h'.1.1.2 z
  have h'' := (overlap A B C U V W).sub_mem h' (overlap_le p)
  obtain ⟨Q,q,w,y⟩ := agree_one (V := U) (B := A) h''.1.2 (by
    rw [inf_comm B A]
    exact fun u hu => x u ⟨hu.1.1,hu.2⟩)
  rw [inf_comm (stable B V)] at q
  have h''' := (overlap A B C U V W).sub_mem h'' (overlap_le q)
  have r := agree_last h''' ((stable (A ⊓ C) ⊥).sub_mem x (fun u hu => w u hu.1)) y
  have add := R.add_mem (R.add_mem (R.add_mem r q) p) n
  rwa [sub_add_cancel,sub_add_cancel,sub_add_cancel] at add

end ThreePlane.Exchange.Triple
