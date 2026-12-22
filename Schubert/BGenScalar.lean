module

public import Schubert.BGenOrders
public import Schubert.BDetScalar
public import Schubert.BDetRows
public import Schubert.BValBalance

@[expose] public section

/-!
# One scalar on the unmarked incidence

All frames give the same scalar. Local frames need only be supplied
near the point under consideration. Only the cuts are excluded when
computing a local signed order, and their contributions are retained.
-/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {Y : ℂ → Total P} {n : ℕ} {D : GraphData Y n}

namespace Sections
variable (S : Sections P) (ψ : Wedge P) (e : Orient P)

def l (j : ι) : W P j →ₗ[ℂ] ℂ := (S.sl j).l

def value (z : Total P) (r : ℂ) : Prop :=
  ∃ (G : E α →ₗ[ℂ] V α β) (Q : V α β →ₗ[ℂ] E β) (v : ι → E α) (m : ∀ j, W P j),
    Function.Injective G ∧ LinearMap.range G = plane z ∧
      Function.Surjective Q ∧ LinearMap.ker Q = plane z ∧
      (∀ j, G (v j) = m j) ∧ (∀ j, m j ≠ 0) ∧
      r = BDet.scalar (W P) i G Q v m S.l ψ.ψ e S.ρ S.τ (reduced a i)

def ratio (z : Total P) : ℂ := Classical.epsilon (S.value ψ e z)

theorem unique (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (C : Clean P) (z : Total P) (r : ℂ) (hr : S.value ψ e z r) : S.ratio ψ e z = r := by
  have h := Classical.epsilon_spec (p:=S.value ψ e z) ⟨r,hr⟩
  obtain ⟨G,Q,v,m,hG,rG,hQ,kQ,hm,nm,eh⟩ := h
  obtain ⟨G',Q',v',m',hG',rG',hQ',kQ',hm',nm',er⟩ := hr
  have hd (j) : finrank ℂ (W P j) + reduced a i j = finrank ℂ (E β) + 1 := by
    rw [finrank_pi]; exact Wdim pos cap P j
  exact eh.trans ((BDet.scalar_eq (W P) i G Q v m S.l ψ.ψ e S.ρ S.τ (reduced a i)
    G' Q' v' m' (plane z) hd (C.lines (relax P z)) hG rG hQ kQ hG' rG' hQ' kQ'
    hm hm' nm nm').trans er.symm)

def p (D : GraphData Y n) (t : ℂ) := LinearMap.det (S.ρ.comp (D.G t).toLinearMap)
def u (D : GraphData Y n) (t : ℂ) := LinearMap.det ((D.Q t).toLinearMap.comp S.τ)
def f (M : Marks D) (t : ℂ) (j : ι) := S.l j (M.m t j)

theorem local_eq (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (C : Clean P) (M : Marks D) :
    ∀ᶠ t in 𝓝 0, S.ratio ψ e (Y t) =
      BVal.scalar i (reduced a i) (Fintype.card α) (Fintype.card β) (Fintype.card ι)
        (M.J ψ e t) (S.f M t) (S.p D t) (S.u D t) := by
  filter_upwards [D.ran,eventually_all.mpr M.good,eventually_all.mpr M.gv] with t ran good gv
  apply S.unique ψ e pos cap C
  refine ⟨(D.G t).toLinearMap,(D.Q t).toLinearMap,M.v t,M.m t,D.inj t,ran,D.sur t,
    (D.ker t).trans ran,gv,fun j he => ?_,?_⟩
  · have hn := (good j).1
    rw [he,map_zero] at hn
    exact zero_ne_one hn
  have he := BDet.change_rows (W P) i (M.v t) (M.m t) (D.Q t).toLinearMap S.l ψ.ψ e M.l
    (fun j => (good j).2) (ψ.alt _) (fun j => by rw [(good j).1]; exact one_ne_zero)
  rw [Finset.prod_eq_one (fun j _ => (good j).1),mul_one] at he
  unfold BVal.scalar BDet.scalar
  rw [he,finrank_pi,finrank_pi]
  rfl

def bad : Set (Total P) := cut P S.T ∪ ⋃ j, cut P (S.sl j).T

theorem bad_finite : S.bad.Finite :=
  S.finite.union (Set.finite_iUnion fun j => (S.sl j).finite)

def order (z : Total P) : ℤ :=
  signedOrder i (reduced a i) (Fintype.card α) (Fintype.card β) (Fintype.card ι)
    (if z ∈ ram P then 1 else 0)
    (fun j => if z ∈ cut P (S.sl j).T then 1 else 0) (if z ∈ cut P S.T then 1 else 0)

theorem local_order (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (hm : 0 < Fintype.card β) (num : ∑ j, reduced a i j + 1 = Fintype.card α * Fintype.card β)
    (C : Clean P) (sm : Smooth P)
    (z : Total P) (n : ℕ) (A : Disk z n)
    (hn : n = 1 ∨ n = 2) (hr : n - 1 = if z ∈ ram P then 1 else 0) :
    LocalOrderOff (S.ratio ψ e) S.bad z (S.order z) := by
  obtain ⟨M⟩ := A.data.lift_marks C
  obtain ⟨ht,hJ⟩ := M.det_order C sm ψ e hn A.g A.affine A.param
  obtain ⟨hu,hp⟩ := M.pl_orders C cap hm num ht S
  have hf := fun j => M.mark_order C cap num ht j (S.sl j)
  have ht' : ∀ j, UnitOrder (fun s => S.f M s j)
      (if z ∈ cut P (S.sl j).T then 1 else 0) := by
    intro j; have x := hf j; rw [A.atZero] at x; exact x
  change UnitOrder (S.p A.data) (if A.Y 0 ∈ cut P S.T then 1 else 0) at hp
  change UnitOrder (S.u A.data) (if A.Y 0 ∈ cut P S.T then 1 else 0) at hu
  rw [A.atZero] at hu hp
  rw [hr] at hJ
  obtain ⟨u,au,nu,eq⟩ := scalar_order i (reduced a i) (Fintype.card α) (Fintype.card β)
    (Fintype.card ι) (f:=S.f M) hJ ht' hp hu
  refine ⟨A.Y,A.U,A.op,A.mem,A.emb,A.atZero,u,au,nu,?_⟩
  filter_upwards [eq,S.local_eq ψ e pos cap C M] with t h h' ok
  rw [h']
  apply h
  by_cases ne : t = 0
  · subst t
    rw [A.atZero] at ok
    have h₁ : z ∉ cut P S.T := fun mem => ok (Or.inl mem)
    have h₂ (j) : z ∉ cut P (S.sl j).T := fun mem => ok (Or.inr (Set.mem_iUnion.mpr ⟨j,mem⟩))
    exact Or.inr ⟨ite_eq_right h₁,fun j => ite_eq_right (h₂ j)⟩
  exact Or.inl ne

end Sections
end Schubert.BGen
