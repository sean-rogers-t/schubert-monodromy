module

public import ThreeGlobal.RealizeLiftOver

/-!
# One coordinate system for all the residual spaces
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

open Module Submodule

variable {q : ℕ} {A M : Submodule K (Vector K d)}

theorem split_with (h : q+n ≤ d) (dis : Disjoint A M) (size : finrank K A + (q+n) = d)
    {z : Vector K n →ₗ[K] Vector K d} (iz : Function.Injective z) (rz : z.range = M) :
    ∃ (g : Vector K d ≃ₗ[K] Vector K d), Adapted A M h g z := by
  have dim : finrank K M = n := by
    rw [← rz,LinearMap.range_eq_map,map_dim iz]
    simp
  obtain ⟨U,compl⟩ := (A ⊔ M).exists_isCompl
  have du : finrank K U = q := by
    have add := direct_dim compl.disjoint
    rw [compl.sup_eq_top,direct_dim dis,dim,finrank_top,finrank_pi,Fintype.card_fin] at add
    omega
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
  refine ⟨g,iz,rz,dis,size,tail,head,fun v hv => ?_⟩
  have van : v ∘ beginning h = 0 := funext fun i => hv _ i.isLt
  change f v - _ ∈ A
  rw [eq,van,map_zero,add_zero,add_sub_cancel_right]
  exact ma _


variable {z : Vector L n →ₗ[L] Vector L d}

theorem conjugate_map_of_commute (τ : L ≃ₐ[K] L) (hz : ∀ v, τ ∘ z v = z (τ ∘ v))
    (P : Submodule L (Vector L n)) :
    conjugatePlane τ (P.map z) = (conjugatePlane τ P).map z := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(hz v).symm⟩
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨_,⟨v,hv,rfl⟩,hz v⟩

theorem normalized_fixed {e : Fin n → Fin d} (hz : ∀ v i, z v (e i) = v i)
    (τ : L ≃ₐ[K] L) (h : conjugatePlane τ z.range = z.range) : ∀ v, τ ∘ z v = z (τ ∘ v) := by
  intro v
  have mem : τ ∘ z v ∈ z.range := by
    rw [← h]
    exact ⟨_,LinearMap.mem_range_self z v,rfl⟩
  obtain ⟨u,hu⟩ := mem
  have eu : u = τ ∘ v := by
    funext i
    rw [← hz u i,hu,Function.comp_apply,hz]
    rfl
  rwa [eu,eq_comm] at hu

theorem normalized_over {e : Fin n → Fin d} {a : Vector K n →ₗ[K] Vector K d}
    (h : ∀ v i, a v (e i) = v i) (v : Vector L n) (i : Fin n) :
    overMap L a v (e i) = v i := by
  rw [overMap_apply]
  simp [h,Pi.single_apply,apply_ite]


end ThreePlane.Exchange.Realize
