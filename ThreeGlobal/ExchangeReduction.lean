module

public import ThreeGlobal.ExchangeMinimum

/-!
# Canonical reduction on the entire solution set

Transport a single exchanged packet along the actual Galois action.
Canonicity forces equivariance. Transitivity of the new balanced problem
makes the resulting map onto. The chosen displacement need not be minimal.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable [Fintype ι] {b d t : VectorZ ι n}


structure Reduction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b t : VectorZ ι n) (f : Fiber ar r → Fiber ar t) : Prop where
  source : Problem K ar r
  target : Problem K ar t
  rule : ∀ X, Change ar X.val (r - b) (dims ι n - r - b) (f X).val
  equivariant : ∀ g X, f (action K ar r g X) = action K ar t g (f X)
  onto : Function.Surjective f

/-- The three Euler equalities needed for the exchange of labels. -/
structure Isotropic (t d : VectorZ ι n) : Prop where
  square : euler d d = 0
  lower : euler (t-d) d = 0
  upper : euler d (dims ι n - t - d) = 0

variable {f : Fiber ar r → Fiber ar t} {X Y : Fiber ar r}

omit [Fintype ι] in
theorem Edge.ranks (e : Edge b X Y) :
    rk (X.val ⊓ Y.val) = r - b ∧ dims ι n - rk (X.val ⊔ Y.val) = dims ι n - r - b := by
  unfold Edge shift at e
  rw [X.property.2] at e
  rw [← e, rk_sup, X.property.2, Y.property.2]
  constructor <;> abel

theorem Reduction.at_edge (u : Reduction K ar r b t f) (e : Edge b X Y) :
    Change ar X.val (rk (X.val ⊓ Y.val)) (dims ι n - rk (X.val ⊔ Y.val)) (f X).val := by
  rw [e.ranks.1, e.ranks.2]
  exact u.rule X

variable [CharZero K] [IsAlgClosed L]

theorem Problem.reduce (q : Problem K ar r) (real : ∃ X Y : Fiber ar r, Edge b X Y) :
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, Reduction K ar r b t f := by
  obtain ⟨X,Y,e⟩ := real
  obtain ⟨T,hT⟩ := change_exists q.free (X.balanced q.zero) (Y.balanced q.zero)
  have bT := hT.balanced q.free (X.balanced q.zero) (Y.balanced q.zero)
  rw [e.ranks.1, e.ranks.2] at hT
  have qt : Problem K ar (rk T) := ⟨q.free,bT.zero⟩
  let y : Fiber ar (rk T) := ⟨T,bT.keep,rfl⟩
  choose g hg using q.orbit X
  let f := fun P => action K ar (rk T) (g P) y
  have rule (P) : Change ar P.val (r - b) (dims ι n - r - b) (f P).val := by
    have h := hT.transport (g P)
    change Change ar (action K ar r (g P) X).val _ _ (f P).val at h
    rwa [hg P] at h
  have equiv (σ : fixing K ar) (P) :
      f (action K ar r σ P) = action K ar (rk T) σ (f P) := by
    apply Subtype.ext
    exact ((rule P).transport σ).unique (rule (action K ar r σ P)) q.free (action K ar r σ P).property.1
      ((action K ar (rk T) σ (f P)).balanced qt.zero)
  refine ⟨rk T,f,q,qt,rule,equiv,?_⟩
  intro Z
  obtain ⟨σ,hσ⟩ := qt.orbit (f X) Z
  exact ⟨_, (equiv σ X).trans hσ⟩

theorem Reduction.uniform (u : Reduction K ar r b t f) (X Y : Fiber ar r) :
    rk (X.val ⊓ (f X).val) = rk (Y.val ⊓ (f Y).val) := by
  obtain ⟨g,rfl⟩ := u.source.orbit X Y
  rw [u.equivariant, action_val, action_val, ← map_inf, rk_move]

theorem Reduction.edge_facts (u : Reduction K ar r b t f) (e : Edge b X Y) :
    let d := shift (f X).val (f Y).val
    Isotropic t d ∧ ∀ P Q : Fiber ar r,
      shift P.val Q.val ≤ b - d + shift (f P).val (f Q).val := by
  have h := X.balanced u.source.zero
  have p := Y.balanced u.source.zero
  have hT := (f X).property.2.trans (f Y).property.2.symm
  have edge := exchange_distance u.source.free h p (u.at_edge e) (u.at_edge e.symm)
    (u.uniform X Y) hT
  have tab := exchange_table u.source.free h p (Y.property.2.trans X.property.2.symm)
    (u.at_edge e) (u.at_edge e.symm) (u.uniform X Y) hT
  dsimp only at tab ⊢
  rw [(f X).property.2] at tab
  refine ⟨⟨tab.1,tab.2.1,tab.2.2⟩,fun P Q => ?_⟩
  have eq : b - shift (f X).val (f Y).val =
      rk (P.val ⊔ (f P).val) - rk (P.val ⊓ (f P).val) := by
    rw [edge,core,show shift X.val Y.val = b from e,sub_sub_cancel,rk_sup,rk_sup,
      u.uniform X P,X.property.2,P.property.2,(f X).property.2,(f P).property.2]
  rw [eq]
  exact shift_bound _ _ _ _ (u.uniform P Q) ((f P).property.2.trans (f Q).property.2.symm)

theorem Reduction.edge_constant (u : Reduction K ar r b t f)
    (e : Edge b X Y) {P Q : Fiber ar r} (e' : Edge b P Q) :
    shift (f P).val (f Q).val = shift (f X).val (f Y).val := by
  have h1 := (u.edge_facts e).2 P Q
  have h2 := (u.edge_facts e').2 X Y
  unfold Edge at e e'
  rw [e'] at h1
  rw [e] at h2
  funext v
  specialize h1 v
  specialize h2 v
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  omega

end ThreePlane.Exchange
