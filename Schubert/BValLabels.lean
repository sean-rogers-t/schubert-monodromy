module

public import Schubert.BValClosed
public import Schubert.BValIntervals

@[expose] public section

/-!
# Matching the lifted hemispheres

Along each open arc of the equator there is a unique matching of
the upper labels with the lower labels. Continuity extends it to
each of the two endpoints, possibly branch values. At the ordinary
point at infinity each lifted label is constant along all three
collapsed sides, so the two exterior matchings coincide.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric
open scoped Classical

variable {X Y : Type} [TopologicalSpace Y] {d : ℕ}
    {p : Y → X} {D : Set X} {T : Finset ℝ}
    {F : Bool → ℝ × ℝ → X} {A : Bool → Fin d → ℝ × ℝ → Y}

structure Labels (p : Y → X) (D : Set X) (F : Bool → ℝ × ℝ → X)
    (A : Bool → Fin d → ℝ × ℝ → Y) : Prop where
  ca : ∀ b i, ContinuousOn (A b i) square
  over : ∀ b i x, x ∈ square → p (A b i x) = F b x
  inj : ∀ b x, x ∈ square → F b x ∉ D → Function.Injective (fun i => A b i x)
  all : ∀ b x, x ∈ square → ∀ y, p y = F b x → ∃ i, A b i x = y

def Agree (A : Bool → Fin d → ℝ × ℝ → Y) (σ : Equiv.Perm (Fin d)) (t : ℝ) : Prop :=
  ∀ i, A true i (t,-1) = A false (σ i) (t,-1)

theorem Hemispheres.infinity_regular (B : Hemispheres D T F) : F true (-1,-1) ∉ D := by
  intro h
  have mem := (B.bad _ left_end).mp h
  exact (B.inside _ mem).1.false

namespace Labels

variable (B : Hemispheres D T F) (L : Labels p D F A)

include B L in
theorem at_ordinary {t : ℝ} (ht : t ∈ segment) (reg : t ∉ T) :
    ∃! σ, Agree A σ t := by
  have hs := B.seam t ht
  have good : F true (t,-1) ∉ D := fun bad => reg ((B.bad t ht).mp bad)
  have iu := L.inj true _ (edge_mem ht) good
  have il := L.inj false _ (edge_mem ht) (hs ▸ good)
  choose σ e using fun i => L.all false _ (edge_mem ht) (A true i (t,-1))
    ((L.over true i _ (edge_mem ht)).trans hs)
  have inj : Function.Injective σ := fun i j h => iu ((e i).symm.trans
    ((congrArg (fun z => A false z (t,-1)) h).trans (e j)))
  let m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)
  exact ⟨m,fun i => (e i).symm,fun m' h => Equiv.ext fun i => il ((h i).symm.trans (e i).symm)⟩

variable [T2Space Y]

include L in
theorem agree_closed (σ : Equiv.Perm (Fin d)) : IsClosed {t ∈ segment | Agree A σ t} := by
  have cont (b i) : ContinuousOn (fun t => A b i (t,-1)) segment :=
    (L.ca b i).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ => edge_mem)
  have eq : {t ∈ segment | Agree A σ t} = segment ∩
      ⋂ i, {t ∈ segment | A true i (t,-1) = A false (σ i) (t,-1)} := by
    ext t
    simp only [mem_ofPred,mem_inter_iff,mem_iInter,Agree]
    exact ⟨fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩,fun h => ⟨h.1,fun i => (h.2 i).2⟩⟩
  rw [eq]
  exact isClosed_Icc.inter (isClosed_iInter fun i =>
    isClosed_Icc.isClosed_eq (cont true i) (cont false (σ i)))

include B L in
theorem on_arc (C : Arcs T) (j : Fin (T.card+1)) :
    ∃ σ, ∀ t ∈ C.arc j, Agree A σ t := by
  let I := Ioo (C.v j.castSucc) (C.v j.succ)
  have lt := C.order (Fin.castSucc_lt_succ (i:=j))
  have ordinary (t) (ht : t ∈ I) :=
    L.at_ordinary B (C.arc_inside j (Ioo_subset_Icc_self ht)) (C.interiors_regular j t ht)
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr lt
  obtain ⟨σ,hs⟩ := (ordinary t ht).exists
  let U (m) := {x ∈ segment | Agree A m x}
  have cover (z) (hz : z ∈ I) : ∃ m, z ∈ U m := by
    obtain ⟨m,hm⟩ := (ordinary z hz).exists
    exact ⟨m,C.arc_inside j (Ioo_subset_Icc_self hz),hm⟩
  have incl : I ⊆ U σ := by
    intro z hz
    obtain ⟨m,hm⟩ := cover z hz
    have same : m = σ := tags_constant (S:=I) isPreconnected_Ioo U id L.agree_closed cover
      (fun _ _ y hy h₁ h₂ => (ordinary y hy).unique h₁.2 h₂.2)
      m σ ⟨z,hz,hm⟩ ⟨t,ht,C.arc_inside j (Ioo_subset_Icc_self ht),hs⟩
    exact same ▸ hm
  have closed : C.arc j ⊆ U σ := by
    rw [Arcs.arc,← closure_Ioo lt.ne]
    exact closure_minimal incl (L.agree_closed σ)
  exact ⟨σ,fun _ h => (closed h).2⟩

include B L in
theorem collapsed (b : Bool) (i : Fin d) {x : ℝ × ℝ} (hx : x ∈ sides) :
    A b i x = A b i (-1,-1) := by
  let Z := p ⁻¹' {F true (-1,-1)}
  have fin : Z.Finite := by
    apply (Set.finite_range fun j => A true j (-1,-1)).subset
    intro y hy
    exact L.all true _ (edge_mem left_end) y hy
  have hit (z) (hz : z ∈ sides) : A b i z ∈ Z :=
    (L.over b i z hz.1).trans (B.collapse b z hz.1 hz.2)
  exact constant_of_finite sides_connected ((L.ca b i).mono fun _ h => h.1)
    fin hit hx ⟨edge_mem left_end,.inl rfl⟩

include B L in
theorem cycle (C : Arcs T) (m : Fin (T.card+1) → Equiv.Perm (Fin d))
    (matchArc : ∀ j t, t ∈ C.arc j → Agree A (m j) t) : m (Fin.last T.card) = m 0 := by
  have he : Agree A (m 0) (-1) := by
    have h := matchArc 0 _ (Set.left_mem_Icc.mpr (C.order Fin.castSucc_lt_succ).le)
    simpa only [Fin.castSucc_zero,C.first] using h
  have h₁ : Agree A (m (Fin.last T.card)) 1 := by
    have h := matchArc (Fin.last T.card) _ (Set.right_mem_Icc.mpr (C.order Fin.castSucc_lt_succ).le)
    rwa [show (Fin.last T.card).succ = Fin.last (T.card+1) from rfl,C.last] at h
  have side : ((1,-1) : ℝ × ℝ) ∈ sides := ⟨edge_mem right_end,.inr (.inl rfl)⟩
  have h₀ : Agree A (m (Fin.last T.card)) (-1) := fun i =>
    (L.collapsed B true i side).symm.trans ((h₁ i).trans (L.collapsed B false _ side))
  have reg : (-1 : ℝ) ∉ T := fun h => (B.inside _ h).1.false
  exact (L.at_ordinary B left_end reg).unique h₀ he

end Labels
end Schubert.BVal

