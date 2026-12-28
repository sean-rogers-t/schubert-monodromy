module

public import ThreeGlobal.ExchangeTightLeast

/-! Compare supports of the entire joint table of ranks for every
nonempty subtuple, without counting occurrences. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Module ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Place

variable {K : Type} [Field K] {u v m a b t L : ℕ}

abbrev MeetTable (t : ℕ) :=
  ∀ r : ℕ, (Fin (r+1) → Fin t) → ℕ × (Fin 8 → Fin 4 → ℕ)

noncomputable def meetTable (f : Fin t → EightPoints K m u v) : MeetTable t :=
  fun _ w => meetProfile (f ∘ w)

theorem pair_entry (f : Fin t → EightPoints K m u v) (i j : Fin t) :
    meetTable f 1 ![i,j] = profile (f i) (f j) := by
  let g := f ∘ ![i,j]
  have s : (⨅ k, (g k).val) = (g 0).val ⊓ (g 1).val := by
    refine le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1)) (le_iInf ?_)
    intro k
    fin_cases k
    · exact inf_le_left
    exact inf_le_right
  exact meetProfile_pair g 0 1 s

variable [CharZero K] [IsAlgClosed K]

theorem table_iff (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm' : m = 2*(a+b))
    (f : Fin t → EightPoints K m u v) (g : Fin t → EightPoints K m a b) :
    meetTable f = meetTable g ↔
      ∀ i j, rankDistance flagPlane 4 (f i) (f j) =
        rankDistance flagPlane 4 (g i) (g j) := by
  have e (i j : Fin t) : rankDistance flagPlane 4 (f i) (f j) =
      rankDistance flagPlane 4 (g i) (g j) ↔
      (profile (f i) (f j)).1 = (profile (g i) (g j)).1 := by
    change (4 : ℤ) - ((profile (f i) (f j)).1 : ℤ) =
      4 - ((profile (g i) (g j)).1 : ℤ) ↔ _
    omega
  constructor
  · intro h i j
    apply (e i j).mpr
    rw [← pair_entry f,← pair_entry g,h]
  intro h
  funext r w
  obtain ⟨y,fy,ly⟩ := meetProfile_least hu hv hm (f ∘ w) 0
  obtain ⟨z,gz,lz⟩ := meetProfile_least ha hb hm' (g ∘ w) 0
  unfold meetTable
  rw [fy,gz]
  apply congrArg eightEntry
  exact le_antisymm ((ly z).trans_eq ((e _ _).mp (h _ _)))
    ((lz y).trans_eq ((e _ _).mp (h _ _)).symm)

def SameMeets (K : Type) [Field K] (m u v a b L : ℕ) : Prop :=
  ∀ t ≤ L, ∀ D : MeetTable t,
    (∃ f : Fin t → EightPoints K m u v, meetTable f = D) ↔
    (∃ g : Fin t → EightPoints K m a b, meetTable g = D)

theorem meets_iff (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm' : m = 2*(a+b)) :
    SameMeets K m u v a b L ↔
    SameNumeric L (fun x y : EightPoints K m u v => rankDistance flagPlane 4 x y)
      (fun x y : EightPoints K m a b => rankDistance flagPlane 4 x y) := by
  have z := fun {s} (f : Fin s → EightPoints K m u v) (g : Fin s → EightPoints K m a b) =>
    table_iff hu hv hm ha hb hm' f g
  constructor
  · intro h t le D
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨g,hg⟩ := (h t le _).mp ⟨f,rfl⟩
      exact ⟨g,fun i j => ((z f g).mp hg.symm i j).symm.trans (hf i j)⟩
    rintro ⟨g,hg⟩
    obtain ⟨f,hf⟩ := (h t le _).mpr ⟨g,rfl⟩
    exact ⟨f,fun i j => ((z f g).mp hf i j).trans (hg i j)⟩
  intro h t le D
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨g,hg⟩ := (h t le (fun i j => rankDistance flagPlane 4 (f i) (f j))).mp
      ⟨f,fun _ _ => rfl⟩
    exact ⟨g,((z f g).mpr fun i j => (hg i j).symm).symm⟩
  rintro ⟨g,rfl⟩
  obtain ⟨f,hf⟩ := (h t le (fun i j => rankDistance flagPlane 4 (g i) (g j))).mpr
    ⟨g,fun _ _ => rfl⟩
  exact ⟨f,(z f g).mpr hf⟩

theorem eight_meets (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 2 ≤ n) (L : ℕ) :
    SameMeets K (4*n-2) (n-1) n n (n-1) L ↔ L ≤ n := by
  rw [meets_iff (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact (eight_contrast K hn).1.observations L

end ThreePlane.Exchange.Wreath.Local
