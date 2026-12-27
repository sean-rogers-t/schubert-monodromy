module

public import ThreeGlobal.ExchangeComponents

/-!
# Letters on a single nearest component

The alphabet of a component consists of its oriented edge labels.
The stabilizer acts on these labels even when two components happen
to contain an identical subquotient label.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


abbrev Pool (b : VectorZ ι n) (P : Fiber ar r) :=
  {u : Label ar // ∃ X : Part b P, u ∈ Out b X.val}

def badge {U V : Part b P} (e : Near U V) : Pool b P :=
  ⟨outLetter U.val V.val,U,Edge.mem_out e⟩

theorem pool_finite [Finite (Fiber ar r)] : Finite (Pool b P) := by
  let : Finite (Alphabet ar r b) := alphabet_finite
  let f : Pool b P → Alphabet ar r b := fun u => ⟨u.val,by
    obtain ⟨X,Y,e,h⟩ := u.property
    exact ⟨X.val,Y,e,h⟩⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z : Alphabet ar r b => z.val) e))

def poolMove (g : stabilizer K b P) (u : Pool b P) : Pool b P :=
  ⟨labelAction K ar g.val u.val,by
    obtain ⟨X,h⟩ := u.property
    exact ⟨partAction K b P g X, (out_move_iff g.val _).mpr h⟩⟩

def poolAction (K : Type) [Field K] [Algebra K L] (b : VectorZ ι n) (P : Fiber ar r) :
    stabilizer K b P →* Perm (Pool b P) where
  toFun g :=
    { toFun := poolMove g
      invFun := poolMove g⁻¹
      left_inv u := Subtype.ext (show labelAction K ar g.val⁻¹ (labelAction K ar g.val u.val)
        = u.val by rw [map_inv,Perm.inv_def,Equiv.symm_apply_apply])
      right_inv u := Subtype.ext (show labelAction K ar g.val (labelAction K ar g.val⁻¹ u.val)
        = u.val by rw [map_inv,Perm.inv_def,Equiv.apply_symm_apply]) }
  map_one' := Perm.ext fun u => Subtype.ext (show labelAction K ar 1 u.val = u.val by
    rw [map_one]; rfl)
  map_mul' g h := Perm.ext fun u => Subtype.ext
    (show labelAction K ar (g.val*h.val) u.val =
      labelAction K ar g.val (labelAction K ar h.val u.val) by rw [map_mul]; rfl)

theorem pool_val (g : stabilizer K b P) (u : Pool b P) :
    (poolAction K b P g u).val = labelAction K ar g.val u.val := rfl

variable [Fintype (Pool b P)] {U V W : Part b P} {u v : Pool b P}

def lowerSide (U : Part b P) : Finset (Pool b P) := by
  classical
  exact Finset.univ.filter fun z => z.val ∈ Out b U.val

@[simp] theorem mem_lowerSide (u : Pool b P) (U : Part b P) :
    u ∈ lowerSide U ↔ u.val ∈ Out b U.val := by
  classical
  simp [lowerSide]

theorem tracks_lower : Tracks (partAction K b P) (poolAction K b P) lowerSide := by
  intro g X u
  rw [mem_lowerSide,mem_lowerSide,pool_val,part_val,out_move_iff]

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Rectangular.upper_iff (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (U : Part b P) (z : Pool b P) :
    z ∉ lowerSide U ↔ z.val ∈ In b U.val := by
  rw [mem_lowerSide]
  refine ⟨fun hz => ?_,fun h h' => Set.disjoint_left.mp (rect.disjoint q m _) h' h⟩
  obtain ⟨V,h⟩ := z.property
  have p := (path_symm V.property).trans U.property
  have he := path_fixed (p := fun X => Out b X ∪ In b X) (fun _ _ => rect.union_eq q m) p
  exact Or.resolve_left ((Set.ext_iff.mp he z.val).mp (Or.inl h)) hz

theorem Rectangular.replace (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) (h : outLetter U.val V.val = u.val)
    (k : outLetter V.val U.val = v.val) :
    Replace (lowerSide U) (lowerSide V) u v := by
  intro z
  rw [mem_lowerSide,mem_lowerSide,rect.exchange_out q m e,h,k,Set.mem_insert_iff,
    Set.mem_sdiff,Set.mem_singleton_iff,Subtype.val_inj,Subtype.val_inj,and_comm]

theorem Rectangular.adj (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) : Adj (lowerSide U) (lowerSide V) := by
  have h : Near V U := Edge.symm e
  exact ⟨badge e,(mem_lowerSide _ _).mpr (Edge.mem_out e),badge h,
    (rect.upper_iff q m _ _).mpr (Edge.mem_in e),rect.replace q m e rfl rfl⟩

theorem Rectangular.lift (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    Lifts (Near (P := P) (b := b)) lowerSide := by
  intro X u hu v hv
  obtain ⟨Y,⟨e,ho,hi⟩,_⟩ := rect.existsUnique_neighbor q iso
    ((mem_lowerSide u X).mp hu) ((rect.upper_iff q m X v).mp hv)
  exact ⟨⟨Y,X.property.tail e⟩,e,rect.replace q m e ho hi⟩

theorem Rectangular.card (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (U V : Part b P) : (lowerSide U).card = (lowerSide V).card := by
  have h := path_internal U V
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (rect.adj q m e).card

end ThreePlane.Exchange
