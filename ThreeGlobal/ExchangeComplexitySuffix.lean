module

public import ThreeGlobal.ExchangeComplexitySuffixProfile

/-!
# A lower bound after both compressions

Assume that every menu in a suffix of the label list offers at least
one ticket with empty left shape and a column of height R−1 on the
right. Neither the score nor the profit is constrained. The fold from
the right retains a distinct state for every profile, even in a trial
that eventually fails its final score test.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

variable {ι : Type} {n k m R B : ℕ}

/-- A permitted ticket at each label in the suffix. -/
def Offered (menu : DP.Menu ι n k m R B) (l : List ι) : Prop :=
  ∀ i ∈ l, ∃ a ∈ menu i, a.left = emptyPart k m ∧ Column a.right

theorem packed {menu : DP.Menu ι n k m R B} {l : List ι} (offered : Offered menu l) :
    Offered (Packed.pack menu) l := by
  intro i hi
  obtain ⟨a,ha,e,col⟩ := offered i hi
  obtain ⟨b,hb,h,_⟩ := Score.improve Packed.keyOf Packed.valueOf ha
  obtain ⟨left,right⟩ := Packed.key_iff.mp h
  exact ⟨b,hb,left.trans e,right.symm ▸ col⟩

variable [DecidableEq ι]

/-- The states that the packed solver keeps for a suffix. -/
abbrev states (menu : DP.Menu ι n k m R B) (l : List ι) :=
  Score.compute transition transition (Packed.pack menu) l

theorem present (hR : 0 < R) (menu : DP.Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) (μ : profile R l.length) :
    ∃ S ∈ states menu l, S.left = emptyPart k m ∧ S.right = output hB μ := by
  induction l with
  | nil =>
    refine ⟨DP.initial ι n k m R B,List.mem_singleton_self _,rfl,?_⟩
    apply get_injective
    funext i
    change 0 = 0 - μ.val i.rev
    exact (Nat.zero_sub _).symm
  | cons i l ih =>
    obtain ⟨a,ha,al,ar⟩ := packed offered i List.mem_cons_self
    obtain ⟨ν,hν⟩ := contributes hR hB ar μ
    obtain ⟨S,hS,sl,sr⟩ := ih (Nat.le_of_succ_le hB)
      (fun j hj => offered j (List.mem_cons_of_mem _ hj)) ν
    let T := DP.insert S i a (emptyPart k m) (output hB μ)
    have mem : T ∈ (Packed.pack menu i).flatMap fun b =>
        (states menu l).flatMap (DP.advance transition transition i b) := by
      refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨S,hS,
        List.mem_flatMap.mpr ⟨emptyPart k m,?_,List.mem_map.mpr ⟨output hB μ,?_,rfl⟩⟩⟩⟩
      · rw [sl,al,mem_transition,binary_empty,ite_eq_left rfl]
        exact Nat.zero_lt_one
      rwa [sr]
    obtain ⟨U,hU,e,_⟩ := Score.improve Score.code Score.objective mem
    exact ⟨U,hU,Score.code_iff.mp e⟩

/-- Profiles inject into actual list positions. -/
theorem retain (hR : 0 < R) (menu : DP.Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) :
    Nonempty (profile R l.length ↪ Fin (states menu l).length) := by
  have pick (μ : profile R l.length) :
      ∃ j : Fin (states menu l).length, ((states menu l).get j).right = output hB μ := by
    obtain ⟨S,hS,_,e⟩ := present hR menu l hB offered μ
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hS
    exact ⟨j,by rw [hj,e]⟩
  choose f hf using pick
  refine ⟨⟨f,fun μ ν e => output_injective hB ?_⟩⟩
  rw [← hf μ,← hf ν,e]

theorem retain_count (hR : 0 < R) (menu : DP.Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) :
    (l.length / R^2 + 1)^(R-1) ≤ (states menu l).length :=
  grid_count hR (retain hR menu l hB offered)

end ThreePlane.Compute.LR.Product.Atlas.Suffix
