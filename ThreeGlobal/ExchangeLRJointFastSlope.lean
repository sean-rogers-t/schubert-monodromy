module

public import ThreeGlobal.ExchangeLRJointFastEnvelope

/-!
# Local inequalities for both extremal ranks

The signs of the Euler weights decide when to take the maximal preimage
and when to take the minimal incoming image. At weight zero the lower
problem prefers enlargement and the upper problem prefers restriction.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

variable {ι L : Type} [Field L] {n : ℕ}
    {ar : ι → Arrows n L} {U H : Packet ι n L} {c w : VectorZ ι n}

def above : ArmVertex ι n → ArmVertex ι n
  | none => none
  | some (i,j) => Fin.lastCases none (fun x => some (i,x.succ)) j

theorem above_source (a : ArmArrow ι n) : above (armSource a) = armTarget a := by
  rcases a with ⟨i,_|j⟩ <;> simp [above,armSource,armTarget]

theorem source_exists (v : ArmVertex ι n) (ne : v ≠ none) :
    ∃ b : ArmArrow ι n, armSource b = v := by
  rcases v with _|⟨i,j⟩
  · contradiction
  cases j using Fin.lastCases with
  | last => exact ⟨(i,none),rfl⟩
  | cast j => exact ⟨(i,some j),rfl⟩

private theorem off_zero {V : Packet ι n L} {v : ArmVertex ι n}
    (away : ∀ u, u ≠ v → V u = U u) (u) (hu : u ≠ v) :
    (rk V - rk U) u = 0 := by
  rw [Pi.sub_apply,sub_eq_zero]
  exact congrArg (fun S : Submodule L _ => (Module.finrank L S : ℤ)) (away u hu)

private theorem off_zero' {V : Packet ι n L} {v : ArmVertex ι n}
    (away : ∀ u, u ≠ v → V u = U u) (u) (hu : u ≠ v) :
    (rk U - rk V) u = 0 := by
  rw [Pi.sub_apply,sub_eq_zero]
  exact (sub_eq_zero.mp (off_zero away u hu)).symm

variable [Fintype ι]

theorem lower_grow (h : preserved ar H) (l : Lower ar H c U) (a : ArmArrow ι n)
    (hs : c (armSource a) ≤ c (armTarget a)) :
    rk H (armSource a) - rk U (armSource a) ≤ rk H (armTarget a) - rk U (armTarget a) := by
  obtain ⟨V,k,up,le,away,e⟩ := grow a l.keep h l.le
  have hs' := weight_left a _ c (off_zero away)
  rw [sub_left,l.zero,sub_zero] at hs'
  have z : euler (rk V) c = 0 := by
    refine le_antisymm ?_ (l.bound V k le)
    rw [hs']
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (rk_mono up _)) (sub_nonpos.mpr hs)
  rwa [le_antisymm (l.greatest V k le z) up] at e

theorem lower_shrink (l : Lower ar H c U) (a : ArmArrow ι n) (ne : armTarget a ≠ none)
    (hs : c (above (armTarget a)) < c (armTarget a)) :
    rk U (armTarget a) ≤ rk U (armSource a) := by
  obtain ⟨V,k,_,down,away,e⟩ := shrink a ne l.keep (bot_preserved ar) bot_le
  obtain ⟨b,hb⟩ := source_exists _ ne
  have eq := weight_left b (rk U-rk V) c (by rw [hb]; exact off_zero' away)
  rw [sub_left,l.zero,← above_source b,hb,Pi.sub_apply] at eq
  rw [rk_bot,Pi.zero_apply,Pi.zero_apply,sub_zero,sub_zero] at e
  by_contra! ht
  have hpos := mul_pos (sub_pos.mpr (e.trans_lt ht)) (sub_pos.mpr hs)
  rw [← eq] at hpos
  exact (not_lt_of_ge (l.bound V k (down.trans l.le))) (by omega)

theorem upper_grow (l : Upper ar H w U) (a : ArmArrow ι n)
    (hs : prior w (armSource a) < w (armSource a)) :
    dims ι n (armSource a) - rk U (armSource a) ≤ dims ι n (armTarget a) - rk U (armTarget a) := by
  obtain ⟨V,k,up,_,away,e⟩ := grow a l.keep (top_preserved ar) le_top
  have eq := weight_right a _ w (off_zero away)
  have z := l.zero
  have g := l.bound V k (l.le.trans up)
  rw [rk_top] at e
  rw [sub_right,Pi.sub_apply] at eq
  rw [sub_right] at z g
  by_contra! ht
  have lt : rk U (armSource a) < rk V (armSource a) := by omega
  have hpos := mul_pos (sub_pos.mpr hs) (sub_pos.mpr lt)
  omega

theorem upper_shrink (h : preserved ar H) (l : Upper ar H w U)
    (a : ArmArrow ι n) (ne : armTarget a ≠ none)
    (hs : w (armTarget a) ≤ w (armSource a)) :
    rk U (armTarget a) - rk H (armTarget a) ≤ rk U (armSource a) - rk H (armSource a) := by
  obtain ⟨V,k,le,down,away,e⟩ := shrink a ne l.keep h l.le
  obtain ⟨b,hb⟩ := source_exists _ ne
  have eq := weight_right b (rk U-rk V) w (by rw [hb]; exact off_zero' away)
  have prev : prior w (armTarget a) = w (armSource a) := by
    rcases a with ⟨i,_|j⟩
    · contradiction
    exact prior_target w i j
  rw [sub_right,hb,prev,Pi.sub_apply] at eq
  have z : euler w (dims ι n - rk V) = 0 := by
    have lo := l.bound V k le
    have h₀ := l.zero
    rw [sub_right] at lo h₀ ⊢
    have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (sub_nonneg.mpr (rk_mono down (armTarget a)))
    omega
  rwa [le_antisymm down (l.least V k le z)] at e

end ThreePlane.Exchange.Algorithm.Joint.Fast
