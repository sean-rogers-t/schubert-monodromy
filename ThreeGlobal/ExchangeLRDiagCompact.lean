module

public import ThreeGlobal.ExchangeLRDiagGraph
public import ThreeGlobal.ExchangeLRDiagPivot

/-!
# Joint limits in the diagonal degeneration

In any two bounded charts the cross-multiplied graph relations are
closed. A lower bound for upper weights and an upper bound for lower
weights force the limiting pivots to agree. Local statements in a
common chart therefore control *all* nearby solutions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open PairSystem Filter
open scoped Topology

abbrev Space (n : ℕ) := Submodule ℂ (Fin n → ℂ)

variable {n k : ℕ} {p q : Fin k → Fin n} {X Y : Mat n k} {t : ℂ}

def Cross (t : ℂ) (X Y : Mat n k) : Prop :=
  ∀ p q, weight q ≤ weight p →
    minor p X * minor q Y = t ^ (weight p - weight q) * minor q X * minor p Y

theorem cross_closed :
    IsClosed {z : ℂ × Mat n k × Mat n k | Cross z.1 z.2.1 z.2.2} := by
  unfold Cross
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  exact isClosed_eq (((continuous_minor p).comp continuous_snd.fst).mul
    ((continuous_minor q).comp continuous_snd.snd))
    (((continuous_fst.pow _).mul ((continuous_minor q).comp continuous_snd.fst)).mul
      ((continuous_minor p).comp continuous_snd.snd))

theorem same_pivots (c : Cross 0 X Y) (hp : StrictMono p) (hq : StrictMono q)
    (xp : minor p X ≠ 0) (yq : minor q Y ≠ 0) (up : Upper p (normAt p X))
    (w : weight q ≤ weight p) : p = q := by
  have e := c p q w
  have nz : minor p X * minor q Y ≠ 0 := mul_ne_zero xp yq
  have eq : weight p = weight q := by
    by_contra neq
    have lt : weight p - weight q ≠ 0 := by omega
    rw [zero_pow lt,zero_mul,zero_mul] at e
    exact nz e
  apply up.eq_of_weight hp hq _ eq
  have ne : minor q X ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at e
    exact nz e
  intro bad
  have f := minor_mul q (normAt p X) (X.submatrix p id)
  rw [normAt_mul xp,bad,zero_mul] at f
  exact ne f

/-- Requiring closedness only on normalized frames avoids any requirement
on lower-rank matrices. -/
def ClosedCharts (k : ℕ) (A : Set (Space n)) : Prop :=
  ∀ p : Fin k → Fin n, IsClosed {X : Mat n k | Chart p X ∧ cols X ∈ A}

def UpperBoundedBelow (k w : ℕ) (A : Set (Space n)) : Prop :=
  ∀ (p : Fin k → Fin n) (X : Mat n k), StrictMono p → Upper p X → cols X ∈ A → w ≤ weight p

def LowerBoundedAbove (k w : ℕ) (B : Set (Space n)) : Prop :=
  ∀ (p : Fin k → Fin n) (Y : Mat n k), StrictMono p → Lower p Y → cols Y ∈ B → weight p ≤ w

def Local (k w : ℕ) (A B : Set (Space n)) (P : ℂ → Space n → Space n → Prop) : Prop :=
  ∀ (p : Fin k → Fin n) (X Y : Mat n k), StrictMono p → weight p = w →
    Upper p X → Lower p Y → cols X ∈ A → cols Y ∈ B →
      ∀ᶠ z in 𝓝 ((0 : ℂ),X,Y), z.1 ≠ 0 →
        Chart p z.2.1 → Chart p z.2.2 → Coupled p z.1 z.2.1 z.2.2 →
        cols z.2.1 ∈ A → cols z.2.2 ∈ B → P z.1 (cols z.2.1) (cols z.2.2)

variable {w : ℕ} {A B : Set (Space n)} {P : ℂ → Space n → Space n → Prop}

theorem common (lo : UpperBoundedBelow k w A) (hi : LowerBoundedAbove k w B)
    (rx : X.rank = k) (ry : Y.rank = k) (ax : cols X ∈ A) (by' : cols Y ∈ B)
    (h : Cross 0 X Y) :
    ∃ p, StrictMono p ∧ weight p = w ∧ minor p X ≠ 0 ∧ minor p Y ≠ 0 ∧
      Upper p (normAt p X) ∧ Lower p (normAt p Y) := by
  obtain ⟨p,mp,hp,u⟩ := upper_exists rx
  obtain ⟨q,mq,hq,l⟩ := lower_exists ry
  have x := lo p _ mp u (by rwa [normAt_cols hp])
  have y := hi q _ mq l (by rwa [normAt_cols hq])
  have eq := same_pivots h mp mq hp hq u (y.trans x)
  subst q
  exact ⟨p,mp,le_antisymm y x,hp,hq,u,l⟩

private def ok (p q : Fin k → Fin n) (A B : Set (Space n))
    (P : ℂ → Space n → Space n → Prop) (t : ℂ) (v : Mat n k × Mat n k) : Prop :=
  t ≠ 0 → Chart p v.1 → Chart q v.2 → Graph t v.1 v.2 →
  cols v.1 ∈ A → cols v.2 ∈ B → P t (cols v.1) (cols v.2)

private theorem at_pair (ca : ClosedCharts k A) (cb : ClosedCharts k B)
    (lo : UpperBoundedBelow k w A) (hi : LowerBoundedAbove k w B) (hl : Local k w A B P)
    (p q : Fin k → Fin n) (X Y : Mat n k) :
    ∀ᶠ z in 𝓝 ((0 : ℂ),X,Y), ok p q A B P z.1 z.2 := by
  by_cases tx : Chart p X ∧ cols X ∈ A
  case neg =>
    have h := (ca p).isOpen_compl.mem_nhds (show X ∈ _ from tx)
    have he := ((continuous_snd.fst :
      Continuous (fun z : ℂ × Mat n k × Mat n k => z.2.1)).continuousAt
        (x := ((0 : ℂ),X,Y))).preimage_mem_nhds h
    exact Eventually.mono he fun _ ne _ a _ _ b _ => (ne ⟨a,b⟩).elim
  by_cases ty : Chart q Y ∧ cols Y ∈ B
  case neg =>
    have h := (cb q).isOpen_compl.mem_nhds (show Y ∈ _ from ty)
    have he := ((continuous_snd.snd :
      Continuous (fun z : ℂ × Mat n k × Mat n k => z.2.2)).continuousAt
        (x := ((0 : ℂ),X,Y))).preimage_mem_nhds h
    exact Eventually.mono he fun _ ne _ _ a _ _ b => (ne ⟨a,b⟩).elim
  by_cases c : Cross 0 X Y
  case neg =>
    have h := (cross_closed (n := n) (k := k)).isOpen_compl.mem_nhds
      (show ((0 : ℂ),X,Y) ∈ _ from c)
    exact Eventually.mono h fun _ ne _ _ _ g _ _ =>
      (ne (fun _ _ h => g.cross h)).elim
  obtain ⟨s,ms,eq,x,y,u,l⟩ := common lo hi tx.1.rank ty.1.rank tx.2 ty.2 c
  have h := hl s _ _ ms eq u l (by rw [normAt_cols x]; exact tx.2)
    (by rw [normAt_cols y]; exact ty.2)
  let f (z : ℂ × Mat n k × Mat n k) := (z.1,normAt s z.2.1,normAt s z.2.2)
  have cont : ContinuousAt f ((0 : ℂ),X,Y) := continuousAt_fst.prodMk
    (((continuousAt_normAt x).comp (x := ((0 : ℂ),X,Y))
      (f := fun z : ℂ × Mat n k × Mat n k => z.2.1)
      continuousAt_snd.fst).prodMk
      ((continuousAt_normAt y).comp (x := ((0 : ℂ),X,Y))
      (f := fun z : ℂ × Mat n k × Mat n k => z.2.2)
        continuousAt_snd.snd))
  have cx : Continuous (fun z : ℂ × Mat n k × Mat n k => minor s z.2.1) :=
    (continuous_minor s).comp continuous_snd.fst
  have cy : Continuous (fun z : ℂ × Mat n k × Mat n k => minor s z.2.2) :=
    (continuous_minor s).comp continuous_snd.snd
  filter_upwards [cont.eventually h,(cx.continuousAt (x := ((0 : ℂ),X,Y))).eventually_ne x,
    (cy.continuousAt (x := ((0 : ℂ),X,Y))).eventually_ne y] with z hz hX hY
  intro ht _ _ g ax b
  have a := normAt_chart hX
  have d := normAt_chart hY
  have res := hz ht a d ((graph_iff ht a d).mp (g.normalize hX hY))
    (by dsimp [f]; rwa [normAt_cols hX]) (by dsimp [f]; rwa [normAt_cols hY])
  dsimp [f] at res
  rwa [normAt_cols hX,normAt_cols hY] at res

private def compactSet (n k : ℕ) : Set (Mat n k) :=
  Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin k => Metric.closedBall (0 : ℂ) 1

private theorem compact (n k : ℕ) : IsCompact (compactSet n k) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

private theorem contains {X : Mat n k} (h : ∀ j i, ‖X j i‖ ≤ 1) : X ∈ compactSet n k := by
  intro j _ i _
  simpa [Metric.mem_closedBall] using h j i

/-- Local control in the complementary echelon charts gives uniform
control on the whole punctured family. -/
theorem exhaust (ca : ClosedCharts k A) (cb : ClosedCharts k B)
    (lo : UpperBoundedBelow k w A) (hi : LowerBoundedAbove k w B) (hl : Local k w A B P) :
    ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → ∀ X Y : Mat n k, X.rank = k → Y.rank = k →
      Graph t X Y → cols X ∈ A → cols Y ∈ B → P t (cols X) (cols Y) := by
  have cover (p q : Fin k → Fin n) :
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ v ∈ compactSet n k ×ˢ compactSet n k, ok p q A B P t v :=
    ((compact n k).prod (compact n k)).eventually_forall_of_forall_eventually
      (P := ok p q A B P) (fun v _ => at_pair ca cb lo hi hl p q v.1 v.2)
  filter_upwards [eventually_all.mpr fun p => eventually_all.mpr (cover p)] with t ht
  intro ne X Y rx ry g ax b
  obtain ⟨p,x,bx⟩ := bounded rx
  obtain ⟨q,y,by'⟩ := bounded ry
  have e := ht p q (normAt p X,normAt q Y) ⟨contains bx,contains by'⟩ ne
    (normAt_chart x) (normAt_chart y) (g.normalize x y)
    (by dsimp; rwa [normAt_cols x]) (by dsimp; rwa [normAt_cols y])
  dsimp at e
  rwa [normAt_cols x,normAt_cols y] at e

end ThreePlane.Compute.LR.Diag
