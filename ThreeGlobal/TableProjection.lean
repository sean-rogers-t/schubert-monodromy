module

public import ThreeGlobal.BlockPrimitive

/-!
# Polynomial witnesses for intersections of arbitrary families

For projections P_i use T with P_i T = T and
1 - T = ∑ X_i (1 - P_i).  Such a T is a projector onto exactly the
intersection of all the indicated spaces.  The formula includes the empty family.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

open LinearMap

variable {L : Type} [Field L]

private theorem factor {V W : Type} [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] (u : V →ₗ[L] W) (v : V →ₗ[L] V)
    (h : ∀ x, u x = 0 → v x = 0) : ∃ t : W →ₗ[L] V, ∀ x, t (u x) = v x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective u.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (v.comp g)
  refine ⟨f,fun x => ?_⟩
  have he : f (u x) = v (g (u.rangeRestrict x)) := DFunLike.congr_fun hf (u.rangeRestrict x)
  rw [he,← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (u.rangeRestrict x))

theorem mem_iff {P : Mat n L} (h : P * P = P) (x : Fin n → L) :
    x ∈ space P ↔ P.mulVec x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    change P.mulVec (P.mulVec y) = P.mulVec y
    rw [Matrix.mulVec_mulVec,h]
  exact fun hx => ⟨x,hx⟩

theorem mem_inter (S : Finset I) (P : I → Mat n L) (x : Fin n → L) :
    x ∈ S.inf (fun i => space (P i)) ↔ ∀ i ∈ S, x ∈ space (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    rw [Finset.inf_insert,Submodule.mem_inf,ih]
    simp

def Cut {R : Type} [CommRing R] (S : Finset I) (P : I → Mat n R)
    (T : Mat n R) (X : I → Mat n R) : Prop :=
  (∀ i ∈ S, P i * T = T) ∧ 1 - T = ∑ i ∈ S, X i * (1 - P i)

theorem Cut.exact {P : I → Mat n L} {T : Mat n L} {X : I → Mat n L}
    {S : Finset I} (h : Cut S P T X) (hp : ∀ i, P i * P i = P i) :
    space T = S.inf (fun i => space (P i)) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [mem_inter]
    intro i hi
    rw [mem_iff (hp i)]
    change (P i).mulVec (T.mulVec x) = T.mulVec x
    rw [Matrix.mulVec_mulVec,h.1 i hi]
  intro x hx
  rw [mem_inter] at hx
  refine ⟨x,?_⟩
  change T.mulVec x = x
  have he := congrArg (fun A => A.mulVec x) h.2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    Finset.sum_eq_zero] at he
  · exact (sub_eq_zero.mp he).symm
  intro i hi
  rw [← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    (mem_iff (hp i) x).mp (hx i hi),sub_self,Matrix.mulVec_zero]

theorem cut_exists (S : Finset I) (P : I → Mat n L) (hp : ∀ i, P i * P i = P i) :
    ∃ X, Cut S P (projection (S.inf (fun i => space (P i)))) X := by
  classical
  let V := Fin n → L
  let T := projection (S.inf (fun i => space (P i)))
  let c := fun i => ((1 : Mat n L) - P i).mulVecLin
  let u : V →ₗ[L] (↥S → V) := LinearMap.pi (fun i => c i.val)
  let v : V →ₗ[L] V := ((1 : Mat n L) - T).mulVecLin
  have hk (x : V) (hx : u x = 0) : v x = 0 := by
    have hm : x ∈ space T := by
      rw [show space T = S.inf (fun i => space (P i)) from projection_space _,mem_inter]
      intro i hi
      rw [mem_iff (hp i)]
      have hz : ((1 : Mat n L) - P i).mulVec x = 0 := congrFun hx ⟨i,hi⟩
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
      exact hz.symm
    change ((1 : Mat n L) - T).mulVec x = 0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,(mem_iff (P := T) (projection_idem _) x).mp hm,sub_self]
  obtain ⟨t,ht⟩ := factor u v hk
  let e : ↥S → V →ₗ[L] (↥S → V) := LinearMap.single L (fun _ => V)
  let X : I → Mat n L := fun i =>
    if hi : i ∈ S then toMatrix' (t.comp (e ⟨i,hi⟩)) else 0
  refine ⟨X,?_,?_⟩
  · intro i hi
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro x
    apply (mem_iff (hp i) _).mp
    apply (mem_inter S P _).mp _ i hi
    change T.mulVecLin x ∈ S.inf (fun j => space (P j))
    rw [← show space T = S.inf (fun j => space (P j)) from projection_space _]
    exact ⟨x,rfl⟩
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  change v x = (∑ i ∈ S, X i * (1 - P i)).mulVec x
  have he : u x = ∑ i : ↥S, e i (c i.val x) := by
    ext j
    simp [e,u,Finset.sum_apply,LinearMap.single_apply,Pi.single_apply]
  rw [← ht,he,map_sum,Matrix.sum_mulVec,← Finset.sum_attach S]
  rw [Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mulVec_mulVec]
  dsimp only [X]
  rw [dite_eq_left i.property]
  exact (DFunLike.congr_fun (LinearMap.mulVecLin_toMatrix' (t.comp (e i))) (c i.val x)).symm

end ThreePlane.Tables
