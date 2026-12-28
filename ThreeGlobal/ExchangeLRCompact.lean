module

public import ThreeGlobal.ExchangeLRGauge
public import ThreeGlobal.ExchangeLRBranch

/-! Local constancy of the number of geometric solutions over the complexes. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}
variable {M N : Mat n} {p r : Anchor n ι} {u v : Point n ι} {x : Data n q d}

open Filter
open scoped Topology

variable {f g : Data n q d → Point n ι}

private theorem separated (hf : Germ p x u f) (hg : Germ r x v g)
    (distinct : ¬ker u.1 ≤ ker v.1) :
    ∀ᶠ y in 𝓝 x, ker (f y).1 ≠ ker (g y).1 := by
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ ker u.1, z ∉ ker v.1 := Set.not_subset.mp distinct
  let diff (y : Data n q d) := z - expose p.1 (lin (f y).1 z)
  have here : lin (g x).1 (diff x) ≠ 0 := by
    have dz : diff x = z := by simp [diff,hf.here,LinearMap.mem_ker.mp hz,expose]
    rw [hg.here,dz]
    exact hz'
  have hd : ContinuousAt diff x := by
    have hc := hf.cont
    unfold diff expose
    simp only [lin_apply,col]
    fun_prop
  have c : ContinuousAt (fun y => lin (g y).1 (diff y)) x :=
    continuous_col.continuousAt.comp (hg.cont.fst.prodMk hd)
  filter_upwards [c.eventually_ne here,hf.lifts] with y ne hy e
  exact ne (LinearMap.mem_ker.mp (show diff y ∈ ker (g y).1 from e ▸ hy.1.remainder z))

theorem Germ.separate (hf : Germ p x u f) (hg : Germ r x v g)
    (distinct : ker u.1 ≠ ker v.1) :
    ∀ᶠ y in 𝓝 x, ker (f y).1 ≠ ker (g y).1 := by
  by_cases h : ker u.1 ≤ ker v.1
  · exact (separated hg hf fun e => distinct (le_antisymm h e)).mono fun _ ne => Ne.symm ne
  exact separated hf hg h

variable [Fintype ι]

def Good (x : Data n q d) :=
  ∀ {p u}, Normal p u → Solved x u → Rigid p x u ∧ Live x u

/-- A chosen local branch in one fixed chart for each solution. -/
structure Sheet (x : Data n q d) (H : ↥(Planes x)) where
  p : Anchor n ι
  u : Point n ι
  normal : Normal p u
  sol : Solved x u
  plane : ker u.1 = H.val
  lift : Data n q d → Point n ι
  germ : Germ p x u lift

theorem sheet_exists (sq : Square n q d) (reg : Good x) (H : ↥(Planes x)) :
    Nonempty (Sheet x H) := by
  obtain ⟨p,u,a,s,e⟩ := represent H.property
  obtain ⟨f,b,c,l,t⟩ := branch sq a s (reg a s).1
  exact ⟨⟨p,u,a,s,e,f,⟨b,c,l,t⟩⟩⟩

variable (b : ∀ H : ↥(Planes x), Sheet x H)

/-- Compactness prevents extra sheets from entering at the limit.
A singular choice of coordinates can be replaced by another. -/
theorem exhaust (reg : Good x) :
    ∀ᶠ y in 𝓝 x, ∀ H ∈ Planes y, ∃ P, ker ((b P).lift y).1 = H := by
  classical
  let B := Metric.closedBall (0 : Point n ι) 1
  have comp : IsCompact B := isCompact_closedBall _ _
  let D (r : Anchor n ι) (y : Data n q d) (v : Point n ι) :=
    Normal r v → Solved y v → ∃ P, ker ((b P).lift y).1 = ker v.1
  have local_cover (r : Anchor n ι) (v : Point n ι) :
      ∀ᶠ z in 𝓝 (x,v), D r z.1 z.2 := by
    by_cases h : Normal r v ∧ Solved x v
    · let P : ↥(Planes x) := ⟨ker v.1,h.1.mem h.2⟩
      have live := (reg (b P).normal (b P).sol).2
      have t := (b P).germ.catches (b P).normal (b P).sol live h.1 (b P).plane
      exact t.mono fun _ hz a s => ⟨P,(hz a s).symm⟩
    have he := (closed_equations (q := q) (d := d) r).isOpen_compl.mem_nhds
      (show (x,v) ∈ _ from h)
    exact Filter.Eventually.mono he fun _ hz a s => (hz ⟨a,s⟩).elim
  have cover (r) : ∀ᶠ y in 𝓝 x, ∀ v ∈ B, D r y v :=
    comp.eventually_forall_of_forall_eventually (P := D r) fun v _ => local_cover r v
  filter_upwards [eventually_all.mpr cover] with y hy H hH
  obtain ⟨r,v,a,s,e,small⟩ := represent_bounded hH
  rw [← e]
  exact hy r v (by simpa [B,Metric.mem_closedBall] using small) a s

theorem trivialize (sq : Square n q d) (reg : Good x) (fin : (Planes x).Finite) :
    ∀ᶠ y in 𝓝 x, Nonempty (↥(Planes x) ≃ ↥(Planes y)) := by
  classical
  let := fin.fintype
  let b : ∀ H : ↥(Planes x), Sheet x H := fun H => Classical.choice (sheet_exists sq reg H)
  have sep (H P : ↥(Planes x)) : ∀ᶠ y in 𝓝 x,
      ker ((b H).lift y).1 = ker ((b P).lift y).1 → H = P := by
    by_cases e : H = P
    · exact Eventually.of_forall fun _ _ => e
    have ne : ker (b H).u.1 ≠ ker (b P).u.1 := by
      rw [(b H).plane,(b P).plane]
      exact fun h => e (Subtype.ext h)
    exact ((b H).germ.separate (b P).germ ne).mono fun _ g he => (g he).elim
  have sep' := eventually_all.mpr fun H => eventually_all.mpr (sep H)
  have good (H : ↥(Planes x)) : ∀ᶠ y in 𝓝 x, ker ((b H).lift y).1 ∈ Planes y :=
    (b H).germ.lifts.mono fun _ t => t.1.mem t.2
  filter_upwards [sep',eventually_all.mpr good,exhaust b reg] with y sy gy ey
  let E : ↥(Planes x) → ↥(Planes y) := fun H => ⟨_,gy H⟩
  refine ⟨Equiv.ofBijective E ⟨fun H P he => sy H P (congrArg Subtype.val he),?_⟩⟩
  intro Q
  obtain ⟨P,hP⟩ := ey Q.val Q.property
  exact ⟨P,Subtype.ext hP⟩

theorem locally_constant (sq : Square n q d) (reg : Good x) (fin : (Planes x).Finite) :
    ∀ᶠ y in 𝓝 x, Nat.card ↥(Planes y) = Nat.card ↥(Planes x) :=
  (trivialize sq reg fin).mono fun _ e => (Nat.card_congr e.some).symm


end ThreePlane.Compute.LR.Chart
