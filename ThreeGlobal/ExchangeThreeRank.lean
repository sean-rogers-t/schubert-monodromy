module

public import ThreeGlobal.ExchangeThreeSum
public import ThreeGlobal.ExchangeGeneric

/-!
# Euler contribution of the three simultaneous restrictions

Compute the overlap by adding its four constraints one at a time.
All needed dimensions follow from the rank formula for a single
matrix restriction and the dimension formula for a sum.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}

def condition (P Q : Packet ι n L) : System ι n L :=
  fun u v => stable (P u) (Q v)

def combined (A B C : Packet ι n L) : System ι n L :=
  joint A B ⊓ condition C C

theorem condition_sup (P Q R S : Packet ι n L) :
    condition P Q ⊔ condition R S = condition (P ⊓ R) (Q ⊔ S) := by
  funext u v
  exact stable_sup _ _ _ _

theorem condition_mono {P Q R S : Packet ι n L} (pr : R ≤ P) (qs : Q ≤ S) :
    condition P Q ≤ condition R S :=
  fun u v _ h x hx => qs v (h x (pr u hx))

variable [Fintype ι]

theorem condition_excess (P Q : Packet ι n L) :
    excess (condition P Q) = euler (rk P) (dims ι n - rk Q) := by
  have h (u v) : coRank (condition P Q) u v = rk P u * (dims ι n - rk Q) v := by
    rw [coRank,condition,stable_rank]
    simp only [rk,dims,Pi.sub_apply]
    ring
  simp only [excess,h,euler]

theorem excess_inf (S T : System ι n L) :
    excess (S ⊓ T) = excess S + excess T - excess (S ⊔ T) := by
  have h (u v) : coRank (S ⊓ T) u v = coRank S u v + coRank T u v - coRank (S ⊔ T) u v := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (S u v) (T u v)
    simp only [coRank,Pi.inf_apply,Pi.sup_apply]
    omega
  simp only [excess,h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem overlap_excess {D E F I U V X : Packet ι n L}
    (df : D ≤ F) (ef : E ≤ F) (id' : I ≤ D) (ie : I ≤ E) (x : X ≤ U ⊓ V) :
    excess (((condition F (U ⊔ V) ⊓ condition D U) ⊓ condition E V) ⊓ condition I X) =
      euler (rk F) (dims ι n - rk (U ⊔ V)) +
      euler (rk D) (dims ι n - rk U) - euler (rk D) (dims ι n - rk (U ⊔ V)) +
      euler (rk E) (dims ι n - rk V) - euler (rk E) (dims ι n - rk (U ⊔ V)) +
      euler (rk I) (dims ι n - rk X) - euler (rk I) (dims ι n - rk (U ⊓ V)) := by
  have first : condition F (U ⊔ V) ⊔ condition D U = condition D (U ⊔ V) := by
    rw [condition_sup,inf_eq_right.mpr df,sup_eq_left.mpr le_sup_left]
  have second : (condition F (U ⊔ V) ⊓ condition D U) ⊔ condition E V =
      condition E (U ⊔ V) := by
    apply le_antisymm
    · exact sup_le (inf_le_left.trans (condition_mono ef le_rfl))
        (condition_mono le_rfl le_sup_right)
    have lower : condition ⊤ U ≤ condition F (U ⊔ V) ⊓ condition D U :=
      le_inf (condition_mono le_top le_sup_left) (condition_mono le_top le_rfl)
    have sub := sup_le_sup lower (le_refl (condition E V))
    rwa [condition_sup,top_inf_eq] at sub
  have third : ((condition F (U ⊔ V) ⊓ condition D U) ⊓ condition E V) ⊔ condition I X =
      condition I (U ⊓ V) := by
    apply le_antisymm
    · refine sup_le ?_ (condition_mono le_rfl x)
      exact fun u v _ h y hy => ⟨h.1.2 y (id' u hy),h.2 y (ie u hy)⟩
    have lower : condition ⊤ (U ⊓ V) ≤ (condition F (U ⊔ V) ⊓ condition D U) ⊓ condition E V :=
      le_inf (le_inf (condition_mono le_top (inf_le_left.trans le_sup_left))
        (condition_mono le_top inf_le_left)) (condition_mono le_top inf_le_right)
    have sub := sup_le_sup lower (le_refl (condition I X))
    rwa [condition_sup,top_inf_eq,sup_eq_left.mpr x] at sub
  rw [excess_inf,third,excess_inf,second,excess_inf,first]
  simp only [condition_excess]

theorem combined_excess (A B C : Packet ι n L) :
    excess (combined A B C) =
      excess (joint A B) + euler (rk C) (dims ι n - rk C) -
      (euler (rk ((A ⊔ B) ⊓ C)) (dims ι n - rk ((A ⊔ B) ⊔ C)) +
      euler (rk (A ⊓ C)) (dims ι n - rk (A ⊔ C)) -
      euler (rk (A ⊓ C)) (dims ι n - rk ((A ⊔ B) ⊔ C)) +
      euler (rk (B ⊓ C)) (dims ι n - rk (B ⊔ C)) -
      euler (rk (B ⊓ C)) (dims ι n - rk ((A ⊔ B) ⊔ C)) +
      euler (rk ((A ⊓ B) ⊓ C)) (dims ι n - rk ((A ⊓ B) ⊔ C)) -
      euler (rk ((A ⊓ B) ⊓ C)) (dims ι n - rk ((A ⊔ C) ⊓ (B ⊔ C)))) := by
  have norm : (A ⊔ C) ⊔ (B ⊔ C) = (A ⊔ B) ⊔ C := by rw [sup_sup_sup_comm,sup_idem]
  have eq : joint A B ⊔ condition C C =
      (((condition ((A ⊔ B) ⊓ C) ((A ⊔ C) ⊔ (B ⊔ C)) ⊓ condition (A ⊓ C) (A ⊔ C)) ⊓
        condition (B ⊓ C) (B ⊔ C)) ⊓ condition ((A ⊓ B) ⊓ C) ((A ⊓ B) ⊔ C)) := by
    rw [norm]
    funext u v
    exact stable_three
  rw [combined,excess_inf,condition_excess,eq,overlap_excess
    (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
    (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)
    (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)),norm]

end ThreePlane.Exchange.Triple
