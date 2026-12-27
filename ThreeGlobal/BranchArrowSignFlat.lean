module

public import ThreeGlobal.BranchArrowSignBuild

/-!
# A branch of constant rank through two critical packets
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

variable [CharZero K] [Fintype ι] {ar : ι → Arrows n L} {a : ι → Arrows n E}

theorem flat_secant
    (ht : (entryIdeal K (entries a)).height = 1)
    (f t : R →ₐ[K] L) (joint : ∀ x y, f x = f y → t x = t y → x = y)
    (φ : R →ₐ[K] Dual E) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (eq : (Branch.base K E).comp φ = ρ)
    (M : Panels ι n R)
    (hf : ∀ b, (M b).map f = matrixOf ar b)
    (hit : ∀ b, (M b).map t = matrixOf ar b)
    (hs : ∀ b, (M b).map ρ = matrixOf a b)
    (hr : ∀ b i j, snd (φ (M b i j)) = 0)
    (U W : g.Graphs R)
    (hU : preserved ar (g.evalAt U f)) (hV : preserved ar (g.evalAt U t))
    (hW : preserved ar (g.evalAt W f)) (hZ : preserved ar (g.evalAt W t))
    (pivot : g.Pivoted (fun v => (U v).map ρ) (fun v => (W v).map ρ))
    (m : ∃ v i j, snd (φ (U v i j)) ≠ 0)
    (s : ∀ v i j, snd (φ (W v i j)) = 0)
    (bU : Balanced a (g.evalAt U ρ)) (bW : Balanced a (g.evalAt W ρ))
    (cU : attained a (g.evalAt U ρ) ≠ ⊤) (cW : attained a (g.evalAt W ρ) ≠ ⊤)
    (oU : Fold a (g.evalAt U ρ)) (oW : Fold a (g.evalAt W ρ)) :
    rk (g.evalAt U f ⊔ g.evalAt W f) = rk (g.evalAt U ρ ⊔ g.evalAt W ρ) ∨
    rk (g.evalAt U t ⊔ g.evalAt W t) = rk (g.evalAt U ρ ⊔ g.evalAt W ρ) := by
  obtain ⟨p,h1,h0,hM,hc⟩ := g.pair_from_lifts f t joint ρ M hf hit U W hU hV hW hZ pivot
  let u := p.map ρ.toRingHom
  let q := p.map φ.toRingHom
  have e : q.map (Branch.base K E).toRingHom = u := by
    rw [show q = _ from rfl,← Pairs.map_comp]
    exact congrArg (fun b : R →ₐ[K] E => p.map b.toRingHom) eq
  have ha (b) : g.arrowsAt u b = matrixOf a b := by
    rw [show u = _ from rfl,g.arrows_map,hM,hs]
  have eu : g.packetAt u true = g.evalAt U ρ := by
    rw [show u = _ from rfl,g.packetAt_map,h1]
  have ew : g.packetAt u false = g.evalAt W ρ := by
    rw [show u = _ from rfl,g.packetAt_map,h0]
  have bal (l) : Balanced a (g.packetAt u l) := by
    cases l
    · exact ew.symm ▸ bW
    exact eu.symm ▸ bU
  have crit (l) : attained a (g.packetAt u l) ≠ ⊤ := by
    cases l
    · exact ew.symm ▸ cW
    exact eu.symm ▸ cU
  have obs (l) : Fold a (g.packetAt u l) := by
    cases l
    · exact ew.symm ▸ oW
    exact eu.symm ▸ oU
  have z : u.normal.zEntry = 0 :=
    funext fun i => congrFun (congrFun (Patch.z_eq_zero _ (hc i.1)) i.2.1) i.2.2
  have hq : g.rise q = 0 := by
    funext b
    rw [rise,show q = _ from rfl,g.arrows_map,hM]
    exact Matrix.ext fun i j => hr b i j
  have stop : g.moves q false = 0 := by
    rw [g.stopped_iff,show q = _ from rfl,g.point_map,h0]
    exact s
  have start : g.moves q true ≠ 0 := by
    rw [Ne,g.stopped_iff,show q = _ from rfl,g.point_map,h1]
    obtain ⟨v,i,j,k⟩ := m
    exact fun h => k (h v i j)
  have : IsLocalHom ((Branch.base K E).comp φ) := eq.symm ▸ (inferInstance : IsLocalHom ρ)
  have flat (j : R →ₐ[K] L) (hz : j ∘ p.normal.zEntry = 0) :
      rk (g.evalAt U j ⊔ g.evalAt W j) = rk (g.evalAt U ρ ⊔ g.evalAt W ρ) := by
    have a := g.flat_of_zero p j ρ hc hz
    rwa [g.packetAt_map,g.packetAt_map,g.packetAt_map,g.packetAt_map,h1,h0] at a
  exact (g.one_constant ht p φ f t joint rfl e ha bal crit obs z hq stop start).imp
    (flat f) (flat t)

theorem flat_lifts [IsDomain R]
    (ht : (entryIdeal K (entries a)).height = 1)
    (j : R →ₐ[K] L) (hj : Function.Injective j) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (U V W : g.Graphs R)
    (hU : preserved ar (g.evalAt U j)) (hV : preserved ar (g.evalAt V j))
    (hW : preserved ar (g.evalAt W j))
    (pivot : g.Pivoted (fun v => (U v).map ρ) (fun v => (W v).map ρ))
    (t : R) (nt : t ≠ 0) (rt : ρ t = 0)
    (scale : ∀ v i k, t ∣ V v i k - U v i k)
    (sharp : ∃ v i k, V v i k - U v i k = t)
    (bU : Balanced a (g.evalAt U ρ)) (bW : Balanced a (g.evalAt W ρ))
    (cU : attained a (g.evalAt U ρ) ≠ ⊤) (cW : attained a (g.evalAt W ρ) ≠ ⊤)
    (oU : Fold a (g.evalAt U ρ)) (oW : Fold a (g.evalAt W ρ)) :
    rk (g.evalAt U j ⊔ g.evalAt W j) = rk (g.evalAt U ρ ⊔ g.evalAt W ρ) ∨
    rk (g.evalAt V j ⊔ g.evalAt W j) = rk (g.evalAt U ρ ⊔ g.evalAt W ρ) := by
  let f := j.comp (Sec.left K t)
  let k := j.comp (Sec.right K t)
  let φ := Sec.jet ρ nt rt
  let res₀ := ρ.comp (Sec.left K t)
  have : IsLocalHom res₀ := Sec.isLocal ρ rt
  have joint (u v) (hu : f u = f v) (hv : k u = k v) : u = v :=
    Sec.ext (hj hu) (hj hv)
  let d := Sec.constant K t
  let C : g.Graphs (Sec K t) := fun v => Matrix.of fun i l =>
    ⟨(U v i l,V v i l),scale v i l⟩
  let F : g.Graphs (Sec K t) := fun v => (W v).map d
  let M : Panels ι n (Sec K t) := fun b => Matrix.of fun i l => d (x ⟨b,i,l⟩)
  have mf (b) : (M b).map f = matrixOf ar b := Matrix.ext fun i l => congrFun ex ⟨b,i,l⟩
  have mk (b) : (M b).map k = matrixOf ar b := Matrix.ext fun i l => congrFun ex ⟨b,i,l⟩
  have ms (b) : (M b).map res₀ = matrixOf a b := Matrix.ext fun i l => congrFun ey ⟨b,i,l⟩
  have const (z : R) : snd (φ (d z)) = 0 := by
    change ρ (Sec.slope (Sec.constant K t z)) = 0
    rw [Sec.slope_const nt, map_zero]
  have m : ∃ v i l, snd (φ (C v i l)) ≠ 0 := by
    obtain ⟨v,i,l,e⟩ := sharp
    have h : Sec.slope (C v i l) = 1 := Sec.slope_eq nt (by rw [mul_one]; exact e)
    refine ⟨v,i,l,?_⟩
    change ρ (Sec.slope (C v i l)) ≠ 0
    rw [h,map_one]
    exact one_ne_zero
  exact g.flat_secant ht f k joint φ res₀ rfl M mf mk ms (fun _ _ _ => const _) C F
    hU hV hW hW pivot m (fun _ _ _ => const _) bU bW cU cW oU oW

end PacketChart

end ThreePlane.Exchange
