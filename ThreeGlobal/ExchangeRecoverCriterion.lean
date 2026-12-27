module

public import ThreeGlobal.ExchangeRecoverDecoration

/-!
# Reconstruction from decorated partition and pair data

Only existence of some permutation isomorphism follows. The given
bijection preserving the data need not itself conjugate the images.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv

variable {G H Q P Ω Ψ I J : Type} [Group G] [Group H] [Group Q] [Group P]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I} {p : P →* Perm J}
  {f : Ω ≃ Ψ} {a : I ≃ J} {xs ys : List (ℕ × ℕ)}

theorem PartitionData.pushforward (data : PartitionData π ρ f) {u : Ω → I} {v : Ψ → J}
    (pr : Projects π q u) (other : Projects ρ p v) (onto : Function.Surjective u)
    (onto' : Function.Surjective v) (act : ∀ x, a (u x) = v (f x)) :
    PartitionData q p a := by
  refine ⟨data.pairs.pushforward pr other onto act,?_⟩
  intro S R hS hR le
  have eq (T : Setoid J) : (T.comap a).comap u = (T.comap v).comap f := by
    rw [← Setoid.comap_comp T a u,← Setoid.comap_comp T v f,show ⇑a ∘ u = v ∘ ⇑f from funext act]
  rw [← pr.supportedModulo onto,← other.supportedModulo onto',eq,eq]
  exact data.indicator _ _ (other.pull hS) (other.pull hR) (fun _ _ h => le h)

theorem projects_onClasses {R : Setoid Ω} (inv : Invariant π R) :
    Projects π (onClasses inv) (Quotient.mk R) :=
  ⟨fun g => ⟨g,fun x => (onClasses_apply inv g x).symm⟩,
    fun g => ⟨g,fun x => (onClasses_apply inv g x).symm⟩⟩

theorem PartitionData.quotient (data : PartitionData π ρ f) {R : Setoid Ψ}
    (inv : Invariant ρ R) :
    ∃ e, PartitionData (onClasses (data.pairs.pull inv)) (onClasses inv) e := by
  let e : Quotient (R.comap f) ≃ Quotient R := Quotient.congr f (fun _ _ => Iff.rfl)
  exact ⟨e,data.pushforward (projects_onClasses _) (projects_onClasses _)
    Quotient.mk_surjective Quotient.mk_surjective (fun _ => rfl)⟩

theorem Reads.pull (r : Reads ρ xs) (data : PartitionData π ρ f) : Reads π xs := by
  induction r generalizing G Ω with
  | point one =>
    obtain ⟨x,hx⟩ := one
    exact .point ⟨f.symm x,fun y => f.eq_symm_apply.mpr (hx _)⟩
  | step b lo hi hr hd _ ih =>
    obtain ⟨e,h⟩ := data.quotient b.invariant
    exact .step (data.bottom b) lo hi ((data.pairs.pairRank _).trans hr)
      (fun x => (classSize_comap f _ x).trans (hd _)) (ih h)

theorem Tower.partitionData_iff (u : Tower π xs) (v : Tower ρ ys) :
    (∃ e, PartitionData π ρ e) ↔ xs = ys := by
  constructor
  · rintro ⟨_,d⟩
    exact u.reads.unique (v.reads.pull d)
  intro eq
  obtain ⟨f,h⟩ := u.same_of_eq v eq
  exact ⟨f,.of_same h⟩

theorem Full.same_iff_partitionData (h : Full π) (k : Full ρ) :
    (∃ e, SameAction π ρ e) ↔ ∃ f, PartitionData π ρ f := by
  obtain ⟨_,u⟩ := h.tower
  obtain ⟨_,v⟩ := k.tower
  exact (u.classifies v).symm.trans (u.partitionData_iff v).symm

end ThreePlane.Exchange.Wreath
