module

public import Schubert.PenFlagFamily

@[expose] public section

/-!
# The subspaces in a two-step flag

For an injection of `K × K × W`, the image of `W` has codimension two
in the range. The directions `(t,1)` and `(1,0)` parametrize precisely
the subspaces strictly between these bounds.
-/

noncomputable section
namespace Schubert.PenFlag
open Module LinearMap

variable {K W V : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]

/-- The common subspace framed by the remaining columns. -/
def tail (L : (K × K × W) →ₗ[K] V) : W →ₗ[K] V :=
  L.comp ((inr K K _).comp (inr K K W))

theorem tail_apply (L : (K × K × W) →ₗ[K] V) (w : W) : tail L w = L (0,0,w) := rfl

variable {L : (K × K × W) →ₗ[K] V} {F : Option K → (K × W) →ₗ[K] V}

theorem tail_injective (inj : Function.Injective L) : Function.Injective (tail L) :=
  fun _ _ h => congrArg (fun p => p.2.2) (inj h)

theorem member_injective (inj : Function.Injective L)
    (h : ∀ t c w, F t (c,w) = L (coord t c w)) (t : Option K) :
    Function.Injective (F t) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ eq
  rw [h,h] at eq
  have e := inj eq
  cases t <;> simp_all only [coord,Prod.mk.injEq]

private theorem distinct (inj : Function.Injective L)
    (h : ∀ t c w, F t (c,w) = L (coord t c w)) :
    Function.Injective (fun t => range (F t)) := by
  intro t u e
  change range (F t) = range (F u) at e
  have hmem : F t (1,0) ∈ range (F u) := e ▸ mem_range_self (F t) _
  obtain ⟨⟨c,w⟩,eq⟩ := hmem
  rw [h,h] at eq
  have he := inj eq
  cases t <;> cases u <;> simp [coord] at he ⊢
  · have first := he.1
    rw [he.2.1,zero_mul] at first
    exact zero_ne_one first
  · exact by simpa [he.2.1] using he.1.symm

omit [AddCommGroup W] [Module K W] in
private theorem coord_exists (b c : K) (w : W) (h : ¬ (b = 0 ∧ c = 0)) :
    ∃ (t : Option K) (r : K), r ≠ 0 ∧ coord t r w = (b,c,w) := by
  by_cases hc : c = 0
  · exact ⟨none,b,fun hb => h ⟨hb,hc⟩,by rw [hc]; rfl⟩
  · exact ⟨some (b/c),c,hc,by simp [coord,mul_div_cancel₀ _ hc]⟩

private theorem member_le (h : ∀ t c w, F t (c,w) = L (coord t c w))
    {P : Submodule K V} (ha : range (tail L) < P) (hm : P ≤ range L) :
    ∃ t, range (F t) ≤ P := by
  obtain ⟨z,hz,hn⟩ := Set.exists_of_ssubset
    (show (range (tail L) : Set V) ⊂ (P : Set V) from ha)
  obtain ⟨⟨b,c,w⟩,rfl⟩ := hm hz
  have nz : ¬ (b = 0 ∧ c = 0) := by
    rintro ⟨rfl,rfl⟩
    exact hn ⟨w,rfl⟩
  obtain ⟨t,r,hr,eq⟩ := coord_exists b c w nz
  have mem (y : W) : F t (0,y) ∈ P := by
    apply ha.le
    exact ⟨y,by rw [tail_apply,h]; cases t <;> simp [coord]⟩
  have first : F t (r,0) ∈ P := by
    have e : F t (r,w) ∈ P := by rw [h,eq]; exact hz
    have sub := P.sub_mem e (mem w)
    rwa [← map_sub,Prod.mk_sub_mk,sub_zero,sub_self] at sub
  refine ⟨t,?_⟩
  rintro _ ⟨⟨a,y⟩,rfl⟩
  have ha' := P.add_mem (P.smul_mem (a/r) first) (mem y)
  rwa [← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,
    add_zero,smul_eq_mul,div_mul_cancel₀ _ hr] at ha'

/-- The entire open interval, including the direction at infinity. -/
theorem flag_interval [FiniteDimensional K W] [FiniteDimensional K V]
    (inj : Function.Injective L) (h : ∀ t c w, F t (c,w) = L (coord t c w)) :
    finrank K (range (tail L)) = finrank K W ∧
    finrank K (range L) = finrank K W + 2 ∧ range (tail L) < range L ∧
    Function.Injective (fun t => range (F t)) ∧
    Set.range (fun t => range (F t)) = {P | range (tail L) < P ∧ P < range L} := by
  have da := finrank_range_of_inj (tail_injective inj)
  have dm : finrank K (range L) = finrank K W + 2 := by
    rw [finrank_range_of_inj inj,finrank_prod,finrank_prod,finrank_self]
    omega
  have df (t) : finrank K (range (F t)) = finrank K W + 1 := by
    rw [finrank_range_of_inj (member_injective inj h t),finrank_prod,finrank_self,add_comm]
  have between (t) : range (tail L) < range (F t) ∧ range (F t) < range L := by
    constructor
    · apply lt_of_le_of_ne
      · rintro _ ⟨w,rfl⟩
        exact ⟨(0,w),by rw [h,tail_apply]; cases t <;> simp [coord]⟩
      · intro e
        rw [e,df] at da
        omega
    · apply lt_of_le_of_ne
      · rintro _ ⟨⟨c,w⟩,rfl⟩
        exact ⟨coord t c w,(h t c w).symm⟩
      · intro e
        rw [← e,df] at dm
        omega
  refine ⟨da,dm,(between none).1.trans (between none).2,distinct inj h,Set.ext ?_⟩
  intro P
  constructor
  · rintro ⟨t,rfl⟩
    exact between t
  · rintro ⟨ha,hm⟩
    obtain ⟨t,ht⟩ := member_le h ha hm.le
    refine ⟨t,Submodule.eq_of_le_of_finrank_le ht ?_⟩
    have dp := Submodule.finrank_lt_finrank_of_lt hm
    rw [dm] at dp
    rw [df]
    omega

end Schubert.PenFlag
