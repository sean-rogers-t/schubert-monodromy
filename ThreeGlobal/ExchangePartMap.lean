module

public import ThreeGlobal.ExchangeJohnson

/-!
# Transport the component theorem back to the original rank vector
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


variable [Fintype ι] {f : Fiber ar r → Fiber ar t}

theorem Reindex.path (i : Reindex b d f) : Path d (f X) (f Y) ↔ Path b X Y := by
  constructor
  · intro path
    have pull : ∀ U V, Path d U V → ∀ A B, f A = U → f B = V → Path b A B := by
      intro U V h
      induction h with
      | refl =>
        intro A B a c
        rw [i.bijective.injective (a.trans c.symm)]
      | @tail V W h e ih =>
        intro A B a c
        obtain ⟨L,hL⟩ := i.bijective.surjective V
        exact (ih A L a hL).tail ((i.edges L B).mpr (by rwa [hL,c]))
    exact pull _ _ path X Y rfl rfl
  intro path
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ((i.edges _ _).mp e)

def Reindex.onPart (i : Reindex b d f) (P : Fiber ar r) : Part b P ≃ Part d (f P) :=
  Equiv.ofBijective (fun U => ⟨f U.val,i.path.mpr U.property⟩) (by
    constructor
    · intro U V h
      exact Subtype.ext (i.bijective.injective (congrArg Subtype.val h))
    rintro ⟨Y,y⟩
    obtain ⟨X,rfl⟩ := i.bijective.surjective Y
    exact ⟨⟨X,i.path.mp y⟩,rfl⟩)

theorem Reindex.near (i : Reindex b d f) (U V : Part b P) :
    Near U V ↔ Near (i.onPart P U) (i.onPart P V) := i.edges U.val V.val

theorem Reindex.missing (i : Reindex b d f) (nc : Missing b P) : Missing d (f P) := by
  obtain ⟨U,V,ne,h⟩ := nc
  exact ⟨_,_,(i.onPart P).injective.ne ne,mt (i.near U V).mpr h⟩

theorem Reduction.stabilizer_iff (u : Reduction K ar r b t f) (i : Reindex b d f)
    (g : fixing K ar) : g ∈ stabilizer K b P ↔ g ∈ stabilizer K d (f P) := by
  change Path b P (action K ar r g P) ↔ Path d (f P) (action K ar t g (f P))
  rw [← u.equivariant,i.path]

theorem Reduction.part_equiv (u : Reduction K ar r b t f) (i : Reindex b d f)
    (P : Fiber ar r) :
    SameAction (partAction K b P) (partAction K d (f P)) (i.onPart P) := by
  constructor
  · intro g
    exact ⟨⟨g.val,(u.stabilizer_iff i _).mp g.property⟩,
      fun U => Subtype.ext (u.equivariant g.val U.val)⟩
  · intro g
    exact ⟨⟨g.val,(u.stabilizer_iff i _).mpr g.property⟩,
      fun U => Subtype.ext (u.equivariant g.val U.val)⟩

theorem Missing.reindex (nc : Missing b P) (u : Reduction K ar r b t f)
    [CharZero K] [IsAlgClosed L] (m : Minimum ar r b) : ∃ d, Reindex b d f := by
  rcases u.dichotomy m with h|i
  · obtain ⟨A,B,ne,e⟩ := nc
    have l : Path b A.val B.val := (path_symm A.property).trans B.property
    exact (e (((h _ _).mp ((h.components _ _).mpr l)).resolve_left
      (fun a => ne (Subtype.ext a)))).elim
  exact i

/-- No primitivity assumption. The conclusion identifies the stabilizer
permutation image and records exactly which pairs are nearest. -/
theorem Problem.component [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (q : Problem K ar r) (m : Minimum ar r b) (nc : Missing b P) :
    ∃ Λ : Type, ∃ _ : Fintype Λ, ∃ j : ℕ, 2 ≤ j ∧ 2*j ≤ Fintype.card Λ ∧
      ∃ e : Part b P ≃ Subsets Λ j,
        SameAction (partAction K b P) (subsetAction Λ j) e ∧
        ∀ U V, Near U V ↔ Adj (e U).val (e V).val := by
  classical
  obtain ⟨t,f,u⟩ := q.reduce m.attains
  obtain ⟨d,i⟩ := nc.reindex u m
  let := u.target.finite
  let : Finite (Pool d (f P)) := pool_finite
  let := Fintype.ofFinite (Pool d (f P))
  obtain ⟨l,h,onto,e,eq,adj⟩ := u.target.johnson i.nearest i.iso (i.missing nc)
  let j := min (width d (f P)) (height d (f P))
  have size : 2*j ≤ Fintype.card (Pool d (f P)) := by
    unfold j height
    unfold height at h
    omega
  have s : SameAction (partAction K d (f P)) (subsetAction _ j) e := by
    refine ⟨fun g => ⟨_,eq g⟩,fun p => ?_⟩
    obtain ⟨g,rfl⟩ := onto p
    exact ⟨g,eq g⟩
  exact ⟨_,_,j,le_min l h,size,_,(u.part_equiv i P).trans s,
    fun U V => (i.near U V).trans (adj _ _)⟩

end ThreePlane.Exchange
