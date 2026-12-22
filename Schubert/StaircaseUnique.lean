module

public import Schubert.StaircaseSlot
public import Schubert.StaircaseImplicit

@[expose] public section

/-!
# Each saturated support gives at most one solution nearby
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


namespace Slice

variable (S : Slice K L C)

theorem center_fixed : S.P S.center = S.center :=
  S.fixed _ fun i r hr => by_contra fun hn => hr ((S.support i r).mp hn)

theorem idem (X : Arr k m s) : S.P (S.P X) = S.P X :=
  S.fixed _ (S.inside X)

theorem unique_near (h : Valid a C) (total : ∑ i, a i = k*m) :
    ∃ U ∈ 𝓝 (0,S.center), ∀ (t : ℂ), t ≠ 0 →
    ∀ X Y : Arr k m s, (t,X) ∈ U → (t,Y) ∈ U →
      Normalized K L X → Normalized K L Y → Low t X → Low t Y → X = Y := by
  choose g hg hs he using slot h total S
  let G : ℂ × Arr k m s → Arr k m s := fun p i r => g i r p
  have sm : ContDiffAt ℂ 1 G (0,S.center) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hg i)
  let F := fun p : ℂ × Arr k m s => S.P p.2 + (G p - S.P (G p))
  have sf : ContDiffAt ℂ 1 F (0,S.center) :=
    (S.P.contDiff.contDiffAt.comp _ contDiffAt_snd).add
      (sm.sub (S.P.contDiff.contDiffAt.comp _ sm))
  have init : ∀ᶠ X in 𝓝 S.center, F (0,X) = X := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hs i)] with X hx
    have eq : G (0,X) = X - mask C X := funext fun i => funext (hx i)
    have fix := S.fixed (mask C X) (by intro i r hr; simp [mask,hr])
    dsimp only [F]
    rw [eq,map_sub,fix]
    abel
  obtain ⟨U,hU,inj⟩ := (implicit_equations sf init).1
  refine ⟨U,hU,fun t nt X Y ux uy nx ny hx hy => ?_⟩
  have eq (Z : Arr k m s) (nz : Normalized K L Z) (lz : Low t Z) :
      F (t,Z) = S.center := by
    have hg0 : G (t,Z) = 0 := funext fun i => funext fun r => he i r t nt Z lz
    simp [F,hg0,(S.condition Z).mpr nz]
  exact congrArg Prod.snd (inj ux uy (Prod.ext rfl ((eq X nx hx).trans (eq Y ny hy).symm)))

end Slice

end Schubert.Staircase
