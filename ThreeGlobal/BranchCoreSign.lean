module

public import ThreeGlobal.BranchCoreAgree

/-!
# One choice of positive ends for all simultaneous swaps

Compare all first derivatives in the quotient of ambient vertex maps
by the maps sending the common lower packet into the upper one.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame
namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r t : VectorZ ι n}



open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X Y : Fiber ar r}

namespace Duo


/-- Distinct regular first derivatives give a sign partition even
when the swaps have no common complement. -/
theorem orient (E : Type) [Field E] {B V : Type} [AddCommGroup V] [Module E V] [CharZero E]
    [LinearOrder B] {α : Type} {w : α → V} {p : α → α}
    {d : α → α → B} {Flat : α → α → Prop}
    {o : α} (mo : p o ≠ o) (nz : w o ≠ 0) (iv : Function.Involutive p)
    (existsFlat : ∀ x y, p x ≠ x → p y ≠ y → Flat x y ∨ Flat (p x) y)
    (eq : ∀ x y, p x ≠ x → p y ≠ y → Flat x y → w x = w y)
    (op : ∀ x y, p x ≠ x → p y ≠ y → Flat (p x) y → -w x = w y)
    (lt : ∀ x y, Flat x y → ¬ Flat (p x) y → d x y < d (p x) y) :
    ∃ S : Set α, (∀ x, p x ≠ x → x ∈ S ∨ p x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, d x y < d (p x) y := by
  have sep : -w o ≠ w o := by
    intro h
    have e : (2 : E) • w o = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact h
    exact nz ((smul_eq_zero.mp e).resolve_left (by norm_num))
  refine ⟨{x | p x ≠ x ∧ w x = w o},?_,?_⟩
  · intro x mx
    rcases existsFlat x o mx mo with h | h
    · exact .inl ⟨mx,eq x o mx mo h⟩
    exact .inr ⟨by rw [iv]; exact Ne.symm mx,eq (p x) o (by rw [iv]; exact Ne.symm mx) mo h⟩
  rintro x ⟨mx,ex⟩ y ⟨my,ey⟩
  have no : ¬Flat (p x) y := fun h => sep (by rw [← ex,op x y mx my h,ey,ex])
  exact lt x y ((existsFlat x y mx my).resolve_right no) no

variable [IsDomain R] [IsLocalHom ρ] [Fintype ι] [CharZero K]
    [IsAlgClosed L] [IsAlgClosed E]

theorem coherent (q : Problem K ar r) (hj : Function.Injective j)
    (hc : Compares (coordField K (entries ar)) j.toRingHom)
    (i : L →ₐ[K] E) (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1)
    (D : ∀ X : Fiber ar r, Duo f j ρ X)
    (iv : Function.Involutive (action K ar r f)) (mx : action K ar r f X ≠ X)
    (flat : ∀ X Y, action K ar r f X ≠ X → action K ar r f Y ≠ Y →
      Flat (D X) (D Y) ∨ Flat ((D X).rev iv) (D Y)) :
    ∃ S : Set (Fiber ar r), (∀ x, action K ar r f x ≠ x → x ∈ S ∨ action K ar r f x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist₀ x y < dist₀ (action K ar r f x) y := by
  let p := action K ar r f
  obtain ⟨u,hu,Z,P,mp,ne⟩ := normalize q hj hc D mx
  have hh (Y) (hy : p Y ≠ Y) := (D Y).fold q hy hj i x ex ey ht
  obtain ⟨hp,cp,fold⟩ := hh P mp
  let W := attained a (D P).special
  obtain ⟨I,T,c⟩ := core_exists a W
  have eq (Y) (hy : p Y ≠ Y) : attained a (D Y).special = W := by
    obtain ⟨h,k,_⟩ := hh Y hy
    exact le_antisymm (common_image ht h.keep hp.keep k) (common_image ht hp.keep h.keep cp)
  have bounds (Y) (hy : p Y ≠ Y) := c.bounds (hh Y hy).1.keep (eq Y hy)
  let B := linearSystem I T
  let w (Y) := B.mkQ (Z Y).vel
  have nz : w P ≠ 0 := by
    intro he
    apply c.nonzero_all ht hp rfl fold _ ((Z P).tangent hu hj x ex ey) ((Z P).nontrivial hu ne)
    exact (Submodule.Quotient.mk_eq_zero B).mp he
  have flip (Y V) : Flat (D (p Y)) (D V) ↔ Flat ((D Y).rev iv) (D V) := by
    unfold Flat p
    rw [special_eq (D (action K ar r f Y)) ((D Y).rev iv) hj]
  have : CharZero E := Algebra.charZero_of_charZero K E
  refine orient E (Flat := fun Y V => Flat (D Y) (D V)) mp nz iv
    (fun Y V my mv => (flat Y V my mv).imp_right (flip Y V).mpr) ?_ ?_ ?_
  · intro Y V my mv h
    apply sub_eq_zero.mp
    unfold w
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero B).mpr (h.agree hj hu (Z Y) (Z V)
      (le_inf (bounds Y my).1 (bounds V mv).1) (sup_le (bounds Y my).2 (bounds V mv).2))
  · intro Y V my mv h
    apply sub_eq_zero.mp
    unfold w
    rw [← map_neg, ← map_sub,← Normalized.rev_vel (Z Y) iv]
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    apply ((flip Y V).mp h).agree hj hu ((Z Y).rev iv) (Z V)
    · rw [rev_special]; exact le_inf (bounds Y my).1 (bounds V mv).1
    · rw [rev_special]; exact sup_le (bounds Y my).2 (bounds V mv).2
  intro Y V h no
  exact h.strict q iv (mt (flip Y V).mpr no)

end Duo

end Branch

end ThreePlane.Exchange
