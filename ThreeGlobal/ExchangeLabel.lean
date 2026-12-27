module

public import ThreeGlobal.ExchangeHomUnique

/-!
# Labels on the two sides of a neighbor

Record the test pairs for which all maps to or from an interval vanish.
The tests may be arbitrary ambient packets. Transposition preserves
both tables by restriction and by composition with vertex projections.
The identity test separates the labels used at any one solution.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ} {ar : ι → Arrows n L}
    {A B C D H P I J I' J' : Packet ι n L}

/-- The two Hom-vanishing tables of a subquotient. -/
@[ext] structure Label (ar : ι → Arrows n L) where
  incoming : Packet ι n L → Packet ι n L → Prop
  outgoing : Packet ι n L → Packet ι n L → Prop

/-- For A ≤ B the label tests maps into and out of B/A. -/
def label (ar : ι → Arrows n L) (A B : Packet ι n L) : Label ar where
  incoming C D := HomZero ar C D A B
  outgoing C D := HomZero ar A B C D

/-- The identity is an admissible test map when both inclusions hold. -/
theorem HomZero.le (h : HomZero ar A B C D) (ac : A ≤ C) (bd : B ≤ D) : B ≤ C := by
  let X : Changes ι n L := fun _ => 1
  have hx : ∀ v, X v ∈ stable (A v) (C v) := by
    intro v x he
    rw [show X v = 1 from rfl, one_mulVec]
    exact ac v he
  have hy : ∀ v, X v ∈ stable (B v) (D v) := by
    intro v x he
    rw [show X v = 1 from rfl, one_mulVec]
    exact bd v he
  have hd (b : ArmArrow ι n) : deltaAt ar X b = 0 := by
    simp only [deltaAt,X,Matrix.one_mul,Matrix.mul_one,sub_self]
  intro v x he
  have hz := h X hx hy (fun b => by rw [hd]; exact Submodule.zero_mem _) v x he
  rwa [show X v = 1 from rfl, one_mulVec] at hz

theorem label_lower_injective (ih : I ≤ H) (hr : rk I = rk I')
    (hz : HomZero ar ⊥ I I H) (he : label ar I H = label ar I' H) :
    I = I' := by
  have hz' : HomZero ar ⊥ I I' H := by
    change (label ar I' H).incoming ⊥ I
    rw [← he]
    exact hz
  exact eq_of_rk_le (hz'.le bot_le ih) hr.ge

theorem label_upper_injective (hj : H ≤ J) (hr : rk J = rk J')
    (hz : HomZero ar H J J ⊤) (he : label ar H J = label ar H J') :
    J = J' := by
  have hz' : HomZero ar H J' J ⊤ := by
    change (label ar H J').outgoing J ⊤
    rw [← he]
    exact hz
  exact (eq_of_rk_le (hz'.le hj le_top) hr.le).symm

theorem label_disjoint (hj : H ≤ J) (hz : HomZero ar H J I H) (hne : H ≠ J) :
    label ar I H ≠ label ar H J := by
  intro he
  have hz' : HomZero ar H J H J := by
    change (label ar H J).incoming H J
    rw [← he]
    exact hz
  exact hne (le_antisymm hj (hz'.le le_rfl le_rfl))

/-- The differential of a composite. -/
theorem deltaAt_mul (ar : ι → Arrows n L) (X Y : Changes ι n L) (b : ArmArrow ι n) :
    deltaAt ar (X * Y) b =
      X (armTarget b) * deltaAt ar Y b + deltaAt ar X b * Y (armSource b) := by
  simp only [deltaAt,Pi.mul_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
    sub_add_sub_cancel]

/-- Change the source from H/(H ∩ P) to (H + P)/P. Restriction and
composition with a vertex projection induce inverse maps. -/
theorem homZero_transpose_source (hH : preserved ar H) (hP : preserved ar P)
    (C D : Packet ι n L) :
    HomZero ar (H ⊓ P) H C D ↔ HomZero ar P (H ⊔ P) C D := by
  constructor
  · intro hz X xp xr xd v x hx
    have xh := hz X (fun w y hy => xp w y hy.2)
      (fun w y hy => xr w y (Submodule.mem_sup_left hy))
      (fun b y hy => xd b y (Submodule.mem_sup_left hy))
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    exact (C v).add_mem (xh v y hy) (xp v z hz)
  intro hz X xi xh xd
  obtain ⟨Q,hq,qp,qr⟩ := vertex_projections H P
  have qd := projection_commutes hH hP Q hq qp
  have h : ∀ v, (X * Q) v ∈ stable ((H ⊔ P) v) (C v) := by
    apply hz (X * Q)
    · intro v x hx
      rw [Pi.mul_apply, ← mulVec_mulVec]
      exact xi v _ (qp v x hx)
    · intro v x hx
      rw [Pi.mul_apply, ← mulVec_mulVec]
      exact xh v _ (qr v x hx)
    intro b x hx
    rw [deltaAt_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (C _).add_mem (xi _ _ (qd b x hx)) (xd b _ (qr _ x hx))
  intro v x hx
  have e := h v x (Submodule.mem_sup_left hx)
  rwa [Pi.mul_apply, ← mulVec_mulVec, hq v x hx] at e

/-- Change the target by the same transposition. -/
theorem homZero_transpose_target (hH : preserved ar H) (hP : preserved ar P)
    (A B : Packet ι n L) :
    HomZero ar A B (H ⊓ P) H ↔ HomZero ar A B P (H ⊔ P) := by
  constructor
  · intro hz X xp xr xd
    obtain ⟨Q,hq,qp,qr⟩ := vertex_projections H P
    have qd := projection_commutes hH hP Q hq qp
    have h : ∀ v, (Q * X) v ∈ stable (B v) ((H ⊓ P) v) := by
      apply hz (Q * X)
      · intro v x hx
        rw [Pi.mul_apply, ← mulVec_mulVec]
        exact qp v _ (xp v x hx)
      · intro v x hx
        rw [Pi.mul_apply, ← mulVec_mulVec]
        exact qr v _ (xr v x hx)
      intro b x hx
      rw [deltaAt_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact ((H ⊓ P) _).add_mem (qp _ _ (xd b x hx)) (qd b _ (xr _ x hx))
    intro v x hx
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (xr v x hx)
    have he := (h v x hx).2
    rw [Pi.mul_apply, ← mulVec_mulVec, ← e, mulVec_add, hq _ _ hy] at he
    have hp := (P v).sub_mem he (qp v z hz).2
    rw [add_sub_cancel_right] at hp
    rw [← e]
    exact (P v).add_mem hp hz
  intro hz X xi xh xd v x hx
  exact ⟨xh v x hx,hz X (fun w y hy => (xi w y hy).2)
    (fun w y hy => Submodule.mem_sup_left (xh w y hy))
    (fun b y hy => (xd b y hy).2) v x hx⟩

/-- The canonical transposition preserves both label tables. -/
theorem label_transpose (hH : preserved ar H) (hP : preserved ar P) :
    label ar (H ⊓ P) H = label ar P (H ⊔ P) :=
  Label.ext (funext fun A => funext fun B => propext (homZero_transpose_target hH hP A B))
    (funext fun C => funext fun D => propext (homZero_transpose_source hH hP C D))

end ThreePlane.Exchange
