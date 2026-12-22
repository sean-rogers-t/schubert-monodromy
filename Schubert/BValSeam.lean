module

public import Schubert.BValLabels

@[expose] public section

/-!
# One matching over a neighborhood forces local sheet separation

If the labels agree by one fixed permutation along all equatorial
parameters in an open base set disjoint from infinity, the projection
is injective on any preconnected portion lying above its ordinary part.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric Topology

variable {X Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ}
    {p : Y → X} {D : Set X} {T : Finset ℝ}
    {F : Bool → ℝ × ℝ → X} {A : Bool → Fin d → ℝ × ℝ → Y}
    {N : Set X} {S : Set Y}

namespace Labels
variable (B : Hemispheres D T F) (L : Labels p D F A)
    (σ : Equiv.Perm (Fin d)) (out : F true (-1,-1) ∉ N)
    (along : ∀ t ∈ segment, F true (t,-1) ∈ N → Agree A σ t)

private def relabel (σ : Equiv.Perm (Fin d)) (b : Bool) : Equiv.Perm (Fin d) :=
  if b then Equiv.refl _ else σ

include B along out in
omit [TopologicalSpace Y] [T2Space Y] in
private theorem align (b c : Bool) (x y : ℝ × ℝ) (hx : x ∈ square) (hy : y ∈ square)
    (he : F b x = F c y) (inN : F b x ∈ N) (i : Fin d) :
    A b (relabel σ b i) x = A c (relabel σ c i) y := by
  rcases B.same b c x y hx hy he with ⟨rfl,rfl⟩ | ⟨rfl,edge⟩ | ⟨side,_⟩
  · rfl
  · obtain ⟨t,u⟩ := x
    change u = -1 at edge
    subst u
    have ht := ((mem_square _).mp hx).1
    cases b <;> cases c
    · rfl
    · exact (along t ht (he ▸ inN) i).symm
    · exact along t ht inN i
    · rfl
  · rw [B.collapse b x hx side] at inN
    exact (out inN).elim

/-- A closed piece joining the corresponding upper and lower sheets. -/
private def piece (A : Bool → Fin d → ℝ × ℝ → Y) (σ : Equiv.Perm (Fin d)) (i : Fin d) :=
  ⋃ b, A b (relabel σ b i) '' square

include L in
private theorem piece_closed (i : Fin d) : IsClosed (piece A σ i) :=
  isClosed_iUnion_of_finite fun b =>
    ((isCompact_closedBall (0 : ℝ × ℝ) 1).image_of_continuousOn (L.ca b _)).isClosed

include B L in
omit [T2Space Y] in
private theorem piece_cover (z : Y) : ∃ i, z ∈ piece A σ i := by
  obtain ⟨b,x,hx,eq⟩ := B.cover (p z)
  obtain ⟨j,hj⟩ := L.all b x hx z eq.symm
  obtain ⟨i,rfl⟩ := (relabel σ b).surjective j
  exact ⟨i,Set.mem_iUnion.mpr ⟨b,x,hx,hj⟩⟩

include B L along out in
omit [T2Space Y] in
private theorem piece_test {i j : Fin d} {u v : Y} (hu : u ∈ piece A σ i) (hv : v ∈ piece A σ j)
    (he : p u = p v) (inN : p u ∈ N) (reg : p u ∉ D) : u = v ↔ i = j := by
  obtain ⟨b,x,hx,rfl⟩ := Set.mem_iUnion.mp hu
  obtain ⟨c,y,hy,rfl⟩ := Set.mem_iUnion.mp hv
  rw [L.over _ _ _ hx] at inN reg he
  rw [L.over _ _ _ hy] at he
  have same := align B σ out along b c x y hx hy he inN j
  constructor
  · intro e
    exact (relabel σ b).injective (L.inj b x hx reg (e.trans same.symm))
  · rintro rfl
    exact same

include B L along out in
theorem local_injective (conn : IsPreconnected S)
    (good : ∀ y ∈ S, p y ∈ N ∧ p y ∉ D) : Set.InjOn p S := by
  have consistent (i j : Fin d) (y : Y) (hy : y ∈ S)
      (hi : y ∈ piece A σ i) (hj : y ∈ piece A σ j) : i = j :=
    (L.piece_test B σ out along hi hj rfl (good y hy).1 (good y hy).2).mp rfl
  intro u hu v hv e
  obtain ⟨i,hi⟩ := L.piece_cover B σ u
  obtain ⟨j,hj⟩ := L.piece_cover B σ v
  apply (L.piece_test B σ out along hi hj e (good u hu).1 (good u hu).2).mpr
  exact tags_constant conn (piece A σ) id (L.piece_closed σ)
    (fun y _ => L.piece_cover B σ y) consistent i j ⟨u,hu,hi⟩ ⟨v,hv,hj⟩

end Labels

variable [TopologicalSpace X] [T2Space X]

/-- Shrink a base neighborhood so that the portion of the equator
inside it is contained in a prescribed parameter interval. -/
theorem Hemispheres.shrink (B : Hemispheres D T F) (cf : ∀ b, ContinuousOn (F b) square)
    {t l r : ℝ} (ht : t ∈ T) (lt : l < t) (tr : t < r) (ml : -1 ≤ l) :
    ∃ N ∈ 𝓝 (F true (t,-1)), F true (-1,-1) ∉ N ∧
      ∀ s ∈ segment, F true (s,-1) ∈ N → s ∈ Ioo l r := by
  let K := segment \ Ioo l r
  let φ (s : ℝ) := F true (s,-1)
  have compact : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have cont : ContinuousOn φ K :=
    (cf true).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => edge_mem h.1)
  have op := (compact.image_of_continuousOn cont).isClosed.isOpen_compl
  have bad := (B.bad t (Ioo_subset_Icc_self (B.inside t ht))).mpr ht
  have avoid : F true (t,-1) ∉ φ '' K := by
    rintro ⟨s,hs,e⟩
    have mt := edge_mem (Ioo_subset_Icc_self (B.inside t ht))
    rcases B.same _ _ _ _ (edge_mem hs.1) mt e with ⟨_,eq⟩ | ⟨eq,_⟩ | ⟨_,side⟩
    · have st : s = t := congrArg Prod.fst eq
      exact hs.2 (st.symm ▸ (show t ∈ Ioo l r from ⟨lt,tr⟩))
    · have st : s = t := congrArg Prod.fst eq
      exact hs.2 (st.symm ▸ (show t ∈ Ioo l r from ⟨lt,tr⟩))
    · exact B.infinity_regular (B.collapse true _ mt side ▸ bad)
  refine ⟨_,op.mem_nhds avoid,fun e => e ⟨-1,⟨left_end,fun h => ml.not_gt h.1⟩,rfl⟩,?_⟩
  exact fun s hs h => by_contra fun no => h ⟨s,⟨hs,no⟩,rfl⟩

end Schubert.BVal

