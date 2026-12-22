module

public import Schubert.BGenCuts
public import Schubert.BDetTangent
public import Schubert.BDetWedge
public import Schubert.BValRam

@[expose] public section

/-! # Orders computed in the same uniformizer on the actual curve -/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {Y : ℂ → Total P} {n : ℕ} {D : GraphData Y n}

/-- A fixed alternating form that computes the derivative of the moving line. -/
structure Wedge (P : Flag ℂ α β a i) where
  ψ : W P i →ₗ[ℂ] W P i →ₗ[ℂ] ℂ
  alt : ∀ w, ψ w w = 0
  order : ∀ g : ℂ → Base P, AffineParam g → ∀ n : ℕ, 0 < n →
    ∀ w : ℂ → W P i, AnalyticAt ℂ w 0 → (w 0 : V α β) ∉ P.lo →
      (∀ᶠ s in 𝓝 (0 : ℂ), (w s : V α β) ∈ underlying (g (s ^ n)).val i) →
      UnitOrder (fun s => ψ (w s) (deriv w s)) (n-1)

omit [Fintype ι] in
theorem wedge (P : Flag ℂ α β a i) : Nonempty (Wedge P) := by
  obtain ⟨ψ,alt,p⟩ := BDet.exists_wedge P
  exact ⟨ψ,alt,p⟩

abbrev Orient (P : Flag ℂ α β a i) :=
  BDet.R ι (E β) ≃ₗ[ℂ] BDet.D (E α) (E β) (W P)

theorem orientation (P : Flag ℂ α β a i) (pos : ∀ j, 0 < a j)
    (cap : ∀ j, a j ≤ Fintype.card β) (total : ∑ j, a j = Fintype.card α * Fintype.card β) :
    Nonempty (Orient P) := by
  have hd := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun j _ => Wdim pos cap P j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hd
  have ht := tot pos total i
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  simp only [BDet.R,BDet.D,E,finrank_prod,finrank_linearMap,finrank_pi,finrank_self,finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ,smul_eq_mul]
  rw [mul_add,mul_one] at hd
  omega

namespace Marks
variable (M : Marks D)

theorem hit_iff (C : Clean P) (j : ι) (S : Slice P j) :
    Y 0 ∈ cut P S.T ↔ S.l (M.m 0 j) = 0 := by
  rw [S.ker]
  constructor
  · rintro ⟨x,hx,hH,nx⟩
    obtain ⟨r,hr⟩ := normal_eq (S:=plane (Y 0) ⊓ W P j)
      (x:=x) ⟨hH,S.le hx⟩ nx (C.lines (relax P (Y 0)) j)
      (M.m 0 j) ⟨M.mem j,(M.m 0 j).property⟩
    exact hr ▸ S.T.smul_mem r hx
  · exact fun h => ⟨M.m 0 j,h,M.mem j,M.ne j⟩

theorem mark_order (C : Clean P)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (num : ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β)
    (ht : M.tangent 0 ≠ 0) (j : ι) (S : Slice P j) :
    UnitOrder (fun s => S.l (M.m s j)) (if Y 0 ∈ cut P S.T then 1 else 0) := by
  have ha : AnalyticAt ℂ (fun s => S.l (M.m s j)) 0 :=
    (S.l.toContinuousLinearMap.analyticAt _).comp (M.am j)
  split
  next hit =>
    obtain ⟨lt,ct⟩ := S.transverse _ hit
    have ne := M.hyper_test C cap num j lt S.le ct ht hit
    refine order_one ha ((M.hit_iff C j S).mp hit) (fun zero => ne ?_)
    rw [← S.ker]
    have d : HasDerivAt (fun s => S.l (M.m s j)) (S.l (M.c 0 j)) 0 :=
      S.l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (M.am j).differentiableAt.hasDerivAt
    exact d.deriv.symm.trans zero
  next miss => exact order_zero ha (mt (M.hit_iff C j S).mpr miss)

theorem pl_orders (C : Clean P)
    (cap : ∀ j, a j ≤ Fintype.card β) (hm : 0 < Fintype.card β)
    (num : ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β)
    (ht : M.tangent 0 ≠ 0) (S : Sections P) :
    UnitOrder (fun t => LinearMap.det ((D.Q t).toLinearMap.comp S.τ))
      (if Y 0 ∈ cut P S.T then 1 else 0) ∧
    UnitOrder (fun t => LinearMap.det (S.ρ.comp (D.G t).toLinearMap))
      (if Y 0 ∈ cut P S.T then 1 else 0) :=
  plucker D.G D.Q (plane (Y 0)) S.T S.τ S.ρ D.ag D.aq (D.inj 0) D.ran.self_of_nhds
    (Eventually.of_forall D.ker) S.inj S.range S.ker (M.plucker_test C cap hm num S.pl ht)

def J (ψ : Wedge P) (e : Orient P) (s : ℂ) :=
  BDet.det (W P) i (M.v s) (M.m s) (D.Q s).toLinearMap M.l ψ.ψ e

theorem det_order (C : Clean P) (sm : Smooth P) (ψ : Wedge P) (e : Orient P)
    (hn : n = 1 ∨ n = 2) (g : ℂ → Base P) (af : AffineParam g)
    (near : ∀ᶠ s in 𝓝 0, projection P (Y s) = g (s ^ n)) :
    M.tangent 0 ≠ 0 ∧ UnitOrder (M.J ψ e) (n-1) := by
  have hm : ∀ᶠ s in 𝓝 (0:ℂ), (M.m s i : V α β) ∈ underlying (g (s ^ n)).val i := by
    filter_upwards [near,M.mm i] with s hg hy
    rw [← hg]
    exact original_mem P (Y s) (C.lines (relax P (Y s))) i _ hy (M.m s i).property
  obtain ⟨u,hu,nu,he⟩ := ψ.order g af n (by omega) (fun s => M.m s i) (M.am i)
    (C.outside (relax P (Y 0)) (M.mem i) (M.ne i)) hm
  have eq : ∀ᶠ s in 𝓝 (0:ℂ), BDet.T (W P) i (M.v s) (M.m s) (D.Q s).toLinearMap
      M.l ψ.ψ (M.tangent s) = (0,0,s^(n-1)*u s) := by
    filter_upwards [M.tangent_eq ψ.ψ,he] with s h h'
    rw [h]
    exact congrArg (fun y : ℂ => ((0 : ι → E β),(0 : ι → ℂ),y)) h'
  have live : M.tangent 0 ≠ 0 := by
    intro bad
    rcases hn with h1|h2
    · have hz := eq.self_of_nhds
      rw [bad,map_zero,h1,Nat.sub_self,pow_zero,one_mul] at hz
      exact nu (congrArg (fun y : BDet.R ι (E β) => y.2.2) hz.symm)
    obtain ⟨x,ne⟩ := D.moves h2
    exact ne (congrArg (fun y : BDet.D (E α) (E β) (W P) => y.1 x) bad)
  have sur := BDet.surjective_T₀ (W P) (M.v 0) (M.m 0) (D.Q 0).toLinearMap M.l
    (plane (Y 0)) (D.G 0).toLinearMap (fun j => (M.gv j).self_of_nhds) M.mem
    (fun j => (M.good j).self_of_nhds.1) D.kernel (D.sur 0)
    (sm (Y 0) (C.lines (relax P (Y 0))))
  exact ⟨live,BDet.det_tangent (W P) i M.v M.m (fun s => (D.Q s).toLinearMap)
    M.l ψ.ψ e M.av (M.am i) (fun y => ev_an D.aq (analyticAt_const (v:=y)))
    sur M.tangent D.ax M.ac live (n-1) u hu nu eq⟩

end Marks
end Schubert.BGen
