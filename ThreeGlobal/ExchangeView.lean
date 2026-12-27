module

public import ThreeGlobal.ExchangeFaces

/-!
# The two orientations of a Johnson component
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}

namespace Way

variable {w : Way} [Fintype (Pool b P)] {U V W : Part b P} {u v : Pool b P}

def view (w : Way) (U : Part b P) : Finset (Pool b P) := by
  classical
  exact match w with
    | lower => lowerSide U
    | upper => (lowerSide U)ᶜ

def size (w : Way) (b : VectorZ ι n) (P : Fiber ar r) [Fintype (Pool b P)] :=
  (w.view (base b P)).card

def removed (w : Way) (e : Near U V) : Pool b P :=
  match w with
  | lower => badge e
  | upper => badge (show Near V U from Edge.symm e)

omit [Fintype (Pool b P)] in
theorem removed_val (w : Way) (e : Near U V) :
    (w.removed e).val = w.tag U.val V.val := by cases w <;> rfl

theorem view_lower (U : Part b P) : lower.view U = lowerSide U := rfl

open scoped Classical in
theorem view_upper (U : Part b P) : upper.view U = (lowerSide U)ᶜ := rfl

theorem size_lower : lower.size b P = width b P := rfl

theorem size_upper : upper.size b P = height b P := by
  classical
  rw [size, view_upper,Finset.card_compl]
  rfl

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem exchange (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) :
    w.removed e ∈ w.view U ∧ w.removed (show Near V U from Edge.symm e) ∉ w.view U ∧
      Replace (w.view U) (w.view V) (w.removed e)
        (w.removed (show Near V U from Edge.symm e)) := by
  classical
  have lo : badge e ∈ lowerSide U := (mem_lowerSide _ _).mpr (Edge.mem_out e)
  have up : badge (show Near V U from Edge.symm e) ∉ lowerSide U :=
    (rect.upper_iff q m _ _).mpr (Edge.mem_in e)
  have rep := rect.replace (u := badge e) (v := badge (show Near V U from Edge.symm e))
    q m e rfl rfl
  cases w
  · exact ⟨lo,up,rep⟩
  exact ⟨Finset.mem_compl.mpr up,fun h => Finset.mem_compl.mp h lo,rep.compl lo up⟩

theorem view_size (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (U : Part b P) : (w.view U).card = w.size b P := by
  classical
  cases w
  · exact rect.card q m U (base b P)
  rw [size, view_upper, view_upper, Finset.card_compl, Finset.card_compl, rect.card q m U (base b P)]

theorem all_tags (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (mem : u ∈ w.view U) :
    ∃ V : Part b P, ∃ e : Near U V, w.removed e = u := by
  classical
  cases w
  · obtain ⟨Y,e,h⟩ := (mem_lowerSide _ _).mp mem
    exact ⟨⟨Y,U.property.tail e⟩,e,Subtype.ext h⟩
  · rw [view_upper,Finset.mem_compl] at mem
    obtain ⟨Y,e,h⟩ := (rect.upper_iff q m _ _).mp mem
    exact ⟨⟨Y,U.property.tail e⟩,e,Subtype.ext h⟩

theorem lift (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Lifts (Near (P := P) (b := b)) (view w) := by
  classical
  cases w
  · exact rect.lift q m iso
  exact (rect.lift q m iso).compl

theorem separates (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Function.Injective (view w (P := P) (b := b)) := by
  classical
  cases w
  · exact rect.separates q m iso
  intro U V h
  rw [view_upper, view_upper] at h
  apply rect.separates q m iso
  simpa using congrArg (fun s : Finset (Pool b P) => sᶜ) h

theorem coordinates (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    ∃ e : Part b P ≃ Subsets (Pool b P) (w.size b P), ∀ U, (e U).val = w.view U := by
  let : Nonempty (Part b P) := ⟨base b P⟩
  let f (U : Part b P) : Subsets (Pool b P) (w.size b P) :=
    ⟨w.view U,w.view_size rect q m U⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ he => w.separates rect q m iso (congrArg Subtype.val he),fun A => ?_⟩
    obtain ⟨U,h⟩ := (w.lift rect q m iso).onto (w.view_size rect q m) A.val A.property
    exact ⟨U,Subtype.ext h⟩
  exact ⟨Equiv.ofBijective f bij,fun _ => rfl⟩

end Way

end ThreePlane.Exchange
