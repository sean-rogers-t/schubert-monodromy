module

public import ThreeGlobal.BranchArrowSignTrend

/-!
# A single direction for the residual equation at a collision
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace PacketChart
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt
variable {r : VectorZ ι n} (g : PacketChart K r)

variable {u : Pairs g.diagram E} {p q a : Pairs g.diagram (Dual E)}
    {ar : ι → Arrows n E}

theorem remove_static (l : Bool) (X : Changes ι n E)
    (right : ∀ v, X v * g.projectAt u l v = X v)
    (left : ∀ v, g.projectAt u l v * X v = 0)
    (h : X ∈ linearSystem (g.packetAt u l) (g.packetAt u l)) : X = 0 := by
  funext v
  apply Matrix.ext_of_mulVec_single
  intro i
  have a : X v *ᵥ Pi.single i 1 ∈ g.packetAt u l v := by
    rw [← right, ← mulVec_mulVec]
    exact h v (Set.mem_univ _) _ (g.proj_range u l v _)
  have f := g.proj_identity u l v _ a
  rw [Pi.zero_apply, Matrix.zero_mulVec]
  rwa [mulVec_mulVec,left,Matrix.zero_mulVec, eq_comm] at f

theorem moves_aligned [CharZero K] [Fintype ι]
    (ht : (entryIdeal K (entries ar)).height = 1)
    (hp : p.map (base K E).toRingHom = u)
    (hq : q.map (base K E).toRingHom = u)
    (ha : a.map (base K E).toRingHom = u)
    (l : Bool) (h : Balanced ar (g.packetAt u l))
    (tp : g.moves p l - g.moves q l ∈ tangents ar (g.packetAt u l))
    (ta : g.moves a l ∈ tangents ar (g.packetAt u l))
    (nz : g.moves a l ≠ 0) :
    ∃ c : E, g.moves p l = g.moves q l + c • g.moves a l := by
  obtain ⟨c,hc⟩ := scalar_tangent ht h ta (mt (g.move_zero_iff ha l).mpr nz) tp
  refine ⟨c,?_⟩
  have e := g.remove_static l _ (u := u) (fun v => by
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_mul, Matrix.smul_mul,
      (g.move_support hp l v).1,(g.move_support hq l v).1,(g.move_support ha l v).1])
    (fun v => by
      simp only [Pi.sub_apply,Pi.smul_apply,Matrix.mul_sub,Matrix.mul_smul,
        (g.move_support hp l v).2,(g.move_support hq l v).2,(g.move_support ha l v).2,
        smul_zero,sub_zero]) hc
  rw [sub_sub,add_comm] at e
  exact sub_eq_zero.mp (by rw [add_comm]; exact e)

theorem sub_tangent (hp : p.map (base K E).toRingHom = u)
    (hq : q.map (base K E).toRingHom = u) (l : Bool)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (hr : ∀ b, (g.rise p - g.rise q) b ∈
      stable (g.packetAt u l (armSource b)) (g.packetAt u l (armTarget b))) :
    g.moves p l - g.moves q l ∈ tangents ar (g.packetAt u l) := by
  intro b _
  have e := Submodule.sub_mem _ (hr b)
    (Submodule.sub_mem _ (g.move_motion hp l ha b) (g.move_motion hq l ha b))
  change deltaAt ar (g.moves p l - g.moves q l) b ∈
    stable (g.packetAt u l (armSource b)) (g.packetAt u l (armTarget b))
  convert e using 1
  simp only [deltaAt,Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem field_add (u : Pairs g.diagram E) (D F : Derivation K E E) (c : E) (l : Bool) :
    g.moves (u.map (fieldJet (D + c • F)).toRingHom) l =
      g.moves (u.map (fieldJet D).toRingHom) l +
      c • g.moves (u.map (fieldJet F).toRingHom) l := by
  funext v
  rw [Pi.add_apply, Pi.smul_apply,moves,moves,moves,
    g.project_map,g.project_map,g.project_map]
  rfl

variable [CharZero K] [Fintype ι]

theorem adjust (ht : (entryIdeal K (entries ar)).height = 1)
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (h : ∀ l, Balanced ar (g.packetAt u l))
    (crit : ∀ l, attained ar (g.packetAt u l) ≠ ⊤)
    (fold : Fold ar (g.packetAt u false)) :
    ∃ D : Derivation K E E,
      g.moves p false = g.moves (u.map (fieldJet D).toRingHom) false ∧
      g.moves p true - g.moves (u.map (fieldJet D).toRingHom) true ∈
        tangents ar (g.packetAt u true) := by
  let W := attained ar (g.packetAt u false)
  obtain ⟨I,S,c⟩ := core_exists ar W
  have eq (l) : attained ar (g.packetAt u l) = W :=
    le_antisymm (common_image ht (h l).keep (h false).keep (crit l))
      (common_image ht (h false).keep (h l).keep (crit false))
  obtain ⟨X,tx,obs⟩ := fold
  obtain ⟨F,hF,hm⟩ := c.moving ht (h false) (eq false) tx obs
  have fm (l) : g.moves (u.map (fieldJet F).toRingHom) l ∈ tangents ar (g.packetAt u l) := by
    apply g.moves_tangent (g.field_base u F) l ha
    rw [g.field_rise u F ha]
    exact fun b x _ => (c.bounds (h l).keep (eq l)).1 _ (hF b x)
  have hr : g.rise p ∈ W := (mem_attained _).mpr ⟨_,g.move_motion hp false ha⟩
  obtain ⟨D,hd⟩ := speed_of_mem ht (h false).keep (crit false) hr
  have dm (l) : g.moves p l - g.moves (u.map (fieldJet D).toRingHom) l ∈
      tangents ar (g.packetAt u l) := by
    apply g.sub_tangent hp (g.field_base u D) l ha
    rw [g.field_rise u D ha,hd,sub_self]
    exact fun _ => Submodule.zero_mem _
  obtain ⟨k,hk⟩ := g.moves_aligned ht hp (g.field_base u D) (g.field_base u F) false
    (h false) (dm false) (fm false) (g.field_move u F false hm)
  refine ⟨D+k • F, by rw [g.field_add,hk], ?_⟩
  rw [g.field_add, ← sub_sub]
  exact Submodule.sub_mem _ (dm true) (Submodule.smul_mem _ k (fm true))

theorem residual_line (ht : (entryIdeal K (entries ar)).height = 1)
    (hp : p.map (base K E).toRingHom = u)
    (ha : ∀ b, g.arrowsAt u b = matrixOf ar b)
    (h : ∀ l, Balanced ar (g.packetAt u l))
    (crit : ∀ l, attained ar (g.packetAt u l) ≠ ⊤)
    (fold : Fold ar (g.packetAt u false))
    (hz : u.normal.zEntry = 0)
    (hr : g.rise p = 0) (h0 : g.moves p false = 0) (h1 : g.moves p true ≠ 0)
    (q : Pairs g.diagram (Dual E)) (hq : q.map (base K E).toRingHom = u) :
    ∃ c : E, snd ∘ q.normal.zEntry = c • (snd ∘ p.normal.zEntry) := by
  obtain ⟨D,e0,t⟩ := g.adjust ht hq ha h crit fold
  have tp := g.moves_tangent hp true ha (by rw [hr]; exact fun b => Submodule.zero_mem _)
  obtain ⟨c,e1⟩ := g.moves_aligned ht hq (g.field_base u D) hp true (h true) t tp h1
  have e := g.trend_plane hq (g.field_base u D) hp c (by
    intro l
    cases l
    · rw [h0,smul_zero,add_zero,e0]
    exact e1)
  have f : snd ∘ (u.map (fieldJet D).toRingHom).normal.zEntry = 0 := by
    rw [normal_z_map,hz]
    exact funext fun _ => map_zero D
  rw [f,zero_add] at e
  exact ⟨c,e⟩

end PacketChart

end ThreePlane.Exchange
