module

public import ThreeGlobal.RealizeSingle

/-!
# Existence of a basis adapted to an interval over the constants
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule

variable {K : Type} [Field K] {d q n : ℕ}
  {A M : Submodule K (Vector K d)}

theorem into_plane {r : ℕ} (dim : finrank K A = r) :
    ∃ z : Vector K r →ₗ[K] Vector K d, Function.Injective z ∧ z.range = A := by
  let e : Vector K r ≃ₗ[K] A := LinearEquiv.ofFinrankEq _ _ (by simp [dim,Vector])
  let z := A.subtype.comp e.toLinearMap
  refine ⟨z,Subtype.val_injective.comp e.injective,?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (e x).property
  intro x hx
  exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

def beginning (h : q+n ≤ d) : Fin q → Fin d := Fin.castLE (by omega)

def ending (h : q+n ≤ d) (i : Fin (d-(q+n))) : Fin d := ⟨q+n+i.val,by omega⟩

def restrictVec {r : ℕ} (u : Fin r → Fin d) : Vector K d →ₗ[K] Vector K r where
  toFun v := v ∘ u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_basis (h : q+n ≤ d) (dis : Disjoint A M) (size : finrank K A + (q+n) = d)
    (dim : finrank K M = n) :
    ∃ (g : Vector K d ≃ₗ[K] Vector K d) (z : Vector K n →ₗ[K] Vector K d), Adapted A M h g z := by
  obtain ⟨U,compl⟩ := (A ⊔ M).exists_isCompl
  have du : finrank K U = q := by
    have add := direct_dim compl.disjoint
    rw [compl.sup_eq_top,direct_dim dis,dim,finrank_top,finrank_pi,Fintype.card_fin] at add
    omega
  obtain ⟨z,iz,rz⟩ := into_plane dim
  obtain ⟨b,ib,rb⟩ := into_plane du
  obtain ⟨a,ia,ra⟩ := into_plane (show finrank K A = d-(q+n) by omega)
  let f := a.comp (restrictVec (ending h)) + z.comp (restrictVec (mid h)) +
    b.comp (restrictVec (beginning h))
  have eq (v) : f v = a (v ∘ ending h) + z (v ∘ mid h) + b (v ∘ beginning h) := rfl
  have ma (v) : a v ∈ A := ra ▸ LinearMap.mem_range_self a v
  have mz (v) : z v ∈ M := rz ▸ LinearMap.mem_range_self z v
  have mb (v) : b v ∈ U := rb ▸ LinearMap.mem_range_self b v
  have incl : A ≤ A ⊔ M := le_sup_left
  have first (v : Vector K d) (hv : f v ∈ A ⊔ M) : v ∘ beginning h = 0 := by
    rw [eq] at hv
    have m := (A ⊔ M).sub_mem hv (mem_sup.mpr ⟨_,ma (v ∘ ending h),_,mz (v ∘ mid h),rfl⟩)
    rw [add_sub_cancel_left] at m
    exact ib ((disjoint_def.mp compl.disjoint _ m (mb _)).trans (map_zero b).symm)
  have cut (v : Vector K d) (hv : f v ∈ A ⊔ M) :
      f v = a (v ∘ ending h) + z (v ∘ mid h) := by rw [eq,first v hv,map_zero,add_zero]
  have next (v : Vector K d) (hv : f v ∈ A) : v ∘ mid h = 0 := by
    rw [cut v (incl hv)] at hv
    have m := A.sub_mem hv (ma (v ∘ ending h))
    rw [add_sub_cancel_left] at m
    exact iz ((disjoint_def.mp dis _ m (mz _)).trans (map_zero z).symm)
  have head (v : Vector K d) (hv : f v ∈ A ⊔ M) (i : Fin d) (lt : i.val < q) : v i = 0 :=
    congrFun (first v hv) ⟨i.val,lt⟩
  have tail (v : Vector K d) (hv : f v ∈ A) (i : Fin d) (lt : i.val < q+n) : v i = 0 := by
    by_cases l : i.val < q
    · exact head v (incl hv) i l
    let j : Fin n := ⟨i.val-q,by omega⟩
    have e : mid h j = i := Fin.ext (by change q+(i.val-q) = i.val; omega)
    rw [← e]
    exact congrFun (next v hv) j
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have zero := LinearMap.mem_ker.mp hv
    have mem : f v ∈ A := zero.symm ▸ A.zero_mem
    have endzero : v ∘ ending h = 0 := by
      rw [cut v (incl mem),next v mem,map_zero,add_zero] at zero
      exact ia (zero.trans (map_zero a).symm)
    change v = 0
    funext i
    by_cases l : i.val < q+n
    · exact tail v mem i l
    let j : Fin (d-(q+n)) := ⟨i.val-(q+n),by omega⟩
    have e : ending h j = i := Fin.ext (by change q+n+(i.val-(q+n)) = i.val; omega)
    rw [← e]
    exact congrFun endzero j
  let g := LinearEquiv.ofBijective f ⟨inj,LinearMap.surjective_of_injective inj⟩
  refine ⟨g,z,iz,rz,dis,size,tail,head,fun v hv => ?_⟩
  have van : v ∘ beginning h = 0 := funext fun i => hv _ i.isLt
  change f v - _ ∈ A
  rw [eq,van,map_zero,add_zero,add_sub_cancel_right]
  exact ma _

end ThreePlane.Exchange.Realize
