module

public import ThreeGlobal.ExchangeLRSliceContinue

/-! Global identification of nearby nonzero fibers using compact exhaustion and separated branches. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology
variable [Fintype ι] {G : κ → Mat n n} {b : κ → Fin k → ℕ}

theorem identify {i j : Children F G a b m}
    (h : cols i.2.1.val = cols j.2.1.val)
    (g : cols i.2.2.val = cols j.2.2.val) : i = j := by
  rcases i with ⟨p,x,y⟩
  rcases j with ⟨q,u,v⟩
  obtain ⟨e,f⟩ := upper_unique p.property.1 q.property.1 x.property.1 u.property.1 h
  have t : p = q := Subtype.ext e
  subst q
  have a₁ : x = u := Subtype.ext f
  have a₂ : y = v := Subtype.ext (y.property.1.chart.unique v.property.1.chart g)
  rw [a₁,a₂]

theorem Sheet.separated {i j : Children F G a b m} (r : Sheet i) (s : Sheet j) :
    ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → cols (r.x t) = cols (s.x t) → i = j := by
  have sep {f g : ℂ → Mat n k} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
      (rf : (f 0).rank = k) (rg : (g 0).rank = k) :
      ∀ᶠ t in 𝓝 (0 : ℂ), (f t).rank = k → (g t).rank = k →
        cols (f t) = cols (g t) → cols (f 0) = cols (g 0) := by
    by_cases e : cols (f 0) = cols (g 0)
    · exact Eventually.of_forall fun _ _ _ _ => e
    filter_upwards [(hf.prodMk hg).eventually (near_distinct rf rg e)] with t ht a b eq
    exact (ht a b eq).elim
  have l := sep r.cx s.cx (by rw [r.x0]; exact i.2.1.property.1.chart.rank)
    (by rw [s.x0]; exact j.2.1.property.1.chart.rank)
  have u := sep r.cy s.cy (by rw [r.y0]; exact i.2.2.property.1.chart.rank)
    (by rw [s.y0]; exact j.2.2.property.1.chart.rank)
  filter_upwards [r.valid,s.valid,l,u] with t rt st lt ut ne eq
  obtain ⟨hx,hy,gr,_⟩ := rt ne
  obtain ⟨kx,ky,gs,_⟩ := st ne
  have ex := lt hx kx eq
  rw [graph_image gr,graph_image gs] at eq
  have ey := ut hy ky (Submodule.map_injective_of_injective (inj (dilate_unit n ne)) eq)
  rw [r.x0,s.x0] at ex
  rw [r.y0,s.y0] at ey
  exact identify ex ey

theorem local_cover (s : ∀ i : Children F G a b m, Sheet i) :
    Local k (mark a) {H | cuts F a m H} {H | cuts G b m H}
      (fun t H _ => ∃ i, cols ((s i).x t) = H) := by
  intro p X Y hp e u v h g
  have d : dim .upper p = total a := Nat.add_right_cancel ((dim_weight hp).trans e)
  let i : Children F G a b m := ⟨⟨p,hp,d⟩,⟨X,u,h⟩,⟨Y,v,g⟩⟩
  filter_upwards [(s i).unique] with z hz _ a₀ b₀ c f l
  exact ⟨i,congrArg cols (hz a₀ b₀ c f l).1.symm⟩

variable [Fintype κ]

theorem Setup.trivialize (D : Setup F G a b m) :
    ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
      Nonempty (Children F G a b m ≃ ↥(planes (family F G t) (Sum.elim a b) m)) := by
  classical
  have := D.finite
  let s := fun i => Classical.choice (D.continue_pair i)
  have cover := exhaust (cuts_closed F a m) (cuts_closed G b m)
    (left_bound D.s D.h) (right_bound D.t D.g D.add) (local_cover s)
  have sep := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (s i).separated (s j)
  filter_upwards [cover,sep,eventually_all.mpr fun i => (s i).valid] with t c z v ne
  let f : Children F G a b m → ↥(planes (family F G t) (Sum.elim a b) m) :=
    fun i => ⟨_,(v i ne).2.2.2⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j h => z i j ne (congrArg Subtype.val h),?_⟩⟩
  intro H
  obtain ⟨X,Y,rx,ry,g,h₁,h₂,e⟩ := graph_rep ne H.property
  obtain ⟨i,hi⟩ := c ne X Y rx ry g h₁ h₂
  exact ⟨i,Subtype.ext (hi.trans e)⟩

open scoped Classical

/-- Cut an arbitrary Schubert problem into two lists, summing independently
over the intermediate partition and its complementary dual. -/
theorem diagonal (s : Shape (Sum.elim a b) n m) :
    genericDegree ℚ n m (Sum.elim a b) = ∑ p : Split a n,
      genericDegree ℚ n m (plus (label p.val) a) *
      genericDegree ℚ n m (plus (dualLabel p.val) b) := by
  obtain ⟨F,G,h,hf,hg⟩ := joint (ι := ι) (κ := κ) (n := n)
  have D : Setup F G a b m := by
    refine ⟨⟨s.size,fun i => s.rows (.inl i),fun i => s.bound (.inl i)⟩,
      ⟨s.size,fun i => s.rows (.inr i),fun i => s.bound (.inr i)⟩,hf,hg,?_⟩
    have ar := s.area
    rw [Fintype.sum_sum_type] at ar
    exact ar
  obtain ⟨t,free,⟨e⟩⟩ := near_free h D.trivialize
  have free' : Free (family F G t) := by
    simp only [scale_eq] at free
    exact free
  exact (degree s free').2.symm.trans ((Nat.card_congr e).symm.trans D.count)

end ThreePlane.Compute.LR.Slice
