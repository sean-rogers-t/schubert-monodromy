module

public import ThreeGlobal.ExchangeOppositeFlags

/-!
# The two-flag test

Two opposite flags exclude a solution as soon as any complementary
pair of rows exceeds the width. If all the sums are equal to the
width, the matching intersections are lines. The unique k-plane is
their span. Other labels are allowed in both statements.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality

variable {K E ι : Type} [Field K] [Field E] {n k m : ℕ} {i j : ι}
  {a : ι → Fin k → ℕ}

private theorem forced {H A B : Submodule E (Fin n → E)} {u v : ℕ}
    (dim : finrank E H = k) (hu : u ≤ finrank E ↥(H ⊓ A))
    (hv : v ≤ finrank E ↥(H ⊓ B)) (lt : k < u + v) :
    0 < finrank E ↥(H ⊓ (A ⊓ B)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (H ⊓ A) (H ⊓ B)
  have l := Submodule.finrank_mono (show (H ⊓ A) ⊔ (H ⊓ B) ≤ H from
    sup_le inf_le_left inf_le_left)
  have eq : (H ⊓ A) ⊓ (H ⊓ B) = H ⊓ (A ⊓ B) := by
    ext x
    simp only [Submodule.mem_inf]
    tauto
  rw [eq] at h
  omega

/-- If a pair of complementary rows overfills the width there is no
generic solution, regardless of the number of further conditions. -/
theorem obstructed (K : Type) [Field K] (hn : n = k + m)
    (hij : i ≠ j) (r : Fin k) (h : m < a i r + a j r.rev) :
    genericDegree K n m a = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun P => ?_⟩)
  have ht : prescribedPivots m (a i) r + prescribedPivots m (a j) r.rev ≤ n := by
    unfold prescribedPivots
    rw [Fin.val_rev]
    omega
  have hp : k < (r.val + 1) + (r.rev.val + 1) := by rw [Fin.val_rev]; omega
  have pos := forced P.property.1 (P.property.2 i r) (P.property.2 j r.rev) hp
  rw [steps,steps,(disjoint_iff.mp (generic_disjoint K hij ht)),inf_bot_eq,finrank_bot] at pos
  exact (lt_irrefl _ pos)

theorem empty_step (g : ι → Frame E (Fin n)) (hn : n = k+m)
    {H : Submodule E (Fin n → E)} (dim : finrank E H = k) (i : ι) (r : Fin k)
    (hr : a i r = 0) : r.val + 1 ≤ finrank E ↥(H ⊓ steps g a m i r) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq H (steps g a m i r)
  have l := Submodule.finrank_le (H ⊔ steps g a m i r)
  rw [finrank_pi,Fintype.card_fin] at l
  rw [steps_dim _ _ hn,prescribedPivots,hr] at h
  omega

private theorem matching_dim (K : Type) [Field K] (hij : i ≠ j)
    {t u : ℕ} (ht : t ≤ n) (hu : u ≤ n) (h : t + u = n+1) :
    finrank (Generic K ι n) ↥(flag (geometricCell K ι n i) t ⊓
      flag (geometricCell K ι n j) u) = 1 := by
  have full : flag (geometricCell K ι n i) t ⊔ flag (geometricCell K ι n j) u = ⊤ :=
    top_unique ((generic_sup K hij t).symm.le.trans
      (sup_le_sup_left (flag_mono _ (show n-t ≤ u by omega)) _))
  have w := Submodule.finrank_sup_add_finrank_inf_eq
    (flag (geometricCell K ι n i) t) (flag (geometricCell K ι n j) u)
  rw [full,finrank_top,finrank_pi,Fintype.card_fin,flag_dim,flag_dim,min_eq_left ht,min_eq_left hu] at w
  exact Nat.add_left_cancel (w.trans h)

private theorem matching_independent (K : Type) [Field K] (hij : i ≠ j)
    {u v : Fin k → ℕ} (uf : StrictMono u) (vf : StrictMono v)
    (eq : ∀ r, u r + v r.rev = n+1) (hu : ∀ r, u r ≤ n) (hv : ∀ r, v r ≤ n)
    {w : Fin k → Fin n → Generic K ι n}
    (hw : ∀ r, w r ∈ flag (geometricCell K ι n i) (u r) ⊓
      flag (geometricCell K ι n j) (v r.rev))
    (nz : ∀ r, w r ≠ 0) : LinearIndependent (Generic K ι n) w := by
  rw [linearIndependent_iff_notMem_span]
  intro r hr
  let F := flag (geometricCell K ι n i)
  let G := flag (geometricCell K ι n j)
  have small : Submodule.span (Generic K ι n) (w '' (Set.univ \ {r})) ≤
      F (u r-1) ⊔ G (v r.rev-1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    rcases lt_or_gt_of_ne (show s ≠ r from hs.2) with h | h
    · have := uf h
      exact Submodule.mem_sup_left (flag_mono _ (show u s ≤ u r-1 by omega) (hw s).1)
    have := vf (Fin.rev_lt_rev.mpr h)
    exact Submodule.mem_sup_right (flag_mono _ (show v s.rev ≤ v r.rev-1 by omega) (hw s).2)
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (small hr)
  have yh : y ∈ F (u r) := by
    rw [eq_sub_iff_add_eq'.mpr e]
    exact Submodule.sub_mem _ (hw r).1 (flag_mono _ (Nat.sub_le ..) hx)
  have e0 := eq r
  have u0 := hu r
  have v0 := hv r.rev
  have yp : y = 0 := Submodule.disjoint_def.mp
    (generic_disjoint K hij (show u r + (v r.rev-1) ≤ n by omega)) y yh hy
  rw [yp,add_zero] at e
  subst x
  exact nz r (Submodule.disjoint_def.mp
    (generic_disjoint K hij (show u r-1 + v r.rev ≤ n by omega)) _ hx (hw r).2)

private theorem initial_span {w : Fin k → Fin n → E}
    (hw : LinearIndependent E w) (r : Fin k)
    (p : Fin k → Fin k) (hp : Function.Injective p)
    (F : Submodule E (Fin n → E)) (h : ∀ s ≤ r, w (p s) ∈ F) :
    r.val + 1 ≤ finrank E ↥(Submodule.span E (Set.range w) ⊓ F) := by
  let f : Fin (r.val + 1) → Fin k := Fin.castLE r.isLt
  have l : Submodule.span E (Set.range (w ∘ (p ∘ f))) ≤ Submodule.span E (Set.range w) ⊓ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨Submodule.subset_span ⟨_,rfl⟩,h (f s) (Nat.le_of_lt_succ s.isLt)⟩
  have b := Submodule.finrank_mono l
  rw [finrank_span_eq_card (hw.comp _ (hp.comp (Fin.castLE_injective _))),
    Fintype.card_fin] at b
  exact b

/-- Each of the k complementary intersections is one-dimensional.
It lies in any solution by the dimension sum inside that solution.
Conversely its span with the other intersections is a solution. -/
theorem complementary [Fintype ι] (K : Type) [Field K]
    (s : Shape a n m) (hij : i ≠ j)
    (comp : ∀ r, a i r + a j r.rev = m)
    (other : ∀ l, l ≠ i → l ≠ j → ∀ r, a l r = 0) :
    genericDegree K n m a = 1 := by
  let g := geometricCell K ι n
  let u := prescribedPivots m (a i)
  let v := prescribedPivots m (a j)
  have hn := s.size
  have hu (r : Fin k) : u r ≤ n := by dsimp [u,prescribedPivots]; omega
  have hv (r : Fin k) : v r ≤ n := by dsimp [v,prescribedPivots]; omega
  have eq (r : Fin k) : u r + v r.rev = n+1 := by
    have := comp r
    dsimp [u,v,prescribedPivots]
    omega
  let line (r : Fin k) := steps g a m i r ⊓ steps g a m j r.rev
  have dim (r : Fin k) : finrank (Generic K ι n) (line r) = 1 :=
    matching_dim K hij (hu r) (hv r.rev) (eq r)
  have live (r : Fin k) : line r ≠ ⊥ := fun h => by
    have t := dim r
    rw [h,finrank_bot] at t
    contradiction
  choose w hw nz using fun r => Submodule.exists_mem_ne_zero_of_ne_bot (live r)
  have li := matching_independent K hij
    (prescribedPivots_strictMono (s.rows i) (s.bound i))
    (prescribedPivots_strictMono (s.rows j) (s.bound j)) eq hu hv hw nz
  let H := Submodule.span (Generic K ι n) (Set.range w)
  have kH : finrank (Generic K ι n) H = k :=
    (finrank_span_eq_card li).trans (Fintype.card_fin _)
  have sol : Solution g a m H := by
    refine ⟨kH,fun l r => ?_⟩
    by_cases hli : l = i
    · subst l
      refine initial_span li r id Function.injective_id _ (fun q hq => ?_)
      exact steps_mono g a s.rows s.bound i hq (hw q).1
    by_cases hlj : l = j
    · subst l
      refine initial_span li r Fin.rev Fin.revPerm.injective _ (fun q hq => ?_)
      have h := (hw q.rev).2
      rw [Fin.rev_rev] at h
      exact steps_mono g a s.rows s.bound j hq h
    exact empty_step g hn kH l r (other l hli hlj r)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨H,sol⟩,fun P => Subtype.ext ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (kH.trans P.property.1.symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  have hp : k < r.val + 1 + (r.rev.val + 1) := by rw [Fin.val_rev]; omega
  have pos := forced P.property.1 (P.property.2 i r) (P.property.2 j r.rev) hp
  have hle : finrank (Generic K ι n) (line r) ≤
      finrank (Generic K ι n) ↥(P.val ⊓ line r) := (dim r).trans_le pos
  have hline := Submodule.eq_of_le_of_finrank_le inf_le_right hle
  exact ((show line r ≤ P.val from hline.symm.le.trans inf_le_left) (hw r))

end ThreePlane.Compute.Opposite
