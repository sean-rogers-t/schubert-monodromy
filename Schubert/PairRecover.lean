module

public import Schubert.PairCoordinates

@[expose] public section

/-!
# Recovery from the ordered-pair parameters

These arguments compare points in two charts over a common extension
field. Unit pivot columns recover the missing common-mark coordinates.
For the remaining marks, a single nonzero coefficient in the secant
equation determines one missing column of the projected tail.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap Matrix

universe u

variable {K L α β ι : Type u} {γ : Type*} [Field K] [Field L] [Fintype α] [DecidableEq α]
  [Fintype β] {a : ι → ℕ} {J : Finset α} {S : Finset ι} {p : Pivot β a S}

theorem kernel_unique (U : Matrix J α L)
    (pivot : ∀ i j : J, U i j.val = if i = j then 1 else 0)
    (v w : α → L) (hv : U *ᵥ v = 0) (hw : U *ᵥ w = 0)
    (rest : ∀ j ∉ J, v j = w j) : v = w := by
  funext t
  by_cases ht : t ∈ J
  · let j : J := ⟨t,ht⟩
    have eq := congrFun (show U *ᵥ (v - w) = 0 by rw [mulVec_sub,hv,hw,sub_self]) j
    change ∑ r, U j r * (v r - w r) = 0 at eq
    rw [Finset.sum_eq_single t] at eq
    · have h : U j t = 1 := (pivot j j).trans (ite_eq_left rfl)
      rw [h,one_mul,sub_eq_zero] at eq
      exact eq
    · intro r _ ne
      by_cases hr : r ∈ J
      · have h : U j r = 0 :=
          (pivot j ⟨r,hr⟩).trans (ite_eq_right fun e => ne (congrArg Subtype.val e.symm))
        rw [h,zero_mul]
      · rw [rest r hr,sub_self,mul_zero]
    · simp
  exact rest t ht

omit [Fintype β] in
theorem tail_unique [Fintype γ] (B C : Matrix β γ L) (v : γ → L)
    (same : B *ᵥ v = C *ᵥ v) (j : γ) (hj : v j ≠ 0)
    (rest : ∀ b t, t ≠ j → B b t = C b t) : B = C := by
  ext b t
  by_cases ht : t = j
  · subst t
    have eq := congrFun (show (B - C) *ᵥ v = 0 by rw [sub_mulVec,same,sub_self]) b
    change ∑ r, (B b r - C b r) * v r = 0 at eq
    rw [Finset.sum_eq_single j] at eq
    · exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hj)
    · intro r _ ne
      rw [rest b r ne,sub_self,zero_mul]
    · simp
  exact rest b t ht

variable {z w z' w' : SFrame K α β a} {c : Chart z w J S p} {d : Chart z' w' J S p}
  {f g : K →+* L}

def Agree (c : Chart z w J S p) (d : Chart z' w' J S p) (f g : K →+* L) : Prop :=
  ∀ j, f (c.parameters j) = g (d.parameters j)

namespace Agree

theorem factors (h : Agree c d f g) : c.U.map f = d.U.map g := by
  ext i j
  by_cases hj : j ∈ J
  · change f (c.U i (⟨j,hj⟩ : J).val) = g (d.U i (⟨j,hj⟩ : J).val)
    rw [c.factor.pivot,d.factor.pivot]
    split <;> simp
  exact h (.inr (.inr (.inl (i,⟨j,hj⟩))))

theorem difference (h : Agree c d f g) :
    (w.1.1 - z.1.1).map f = (w'.1.1 - z'.1.1).map g := by
  rw [c.factor.eq,d.factor.eq,Matrix.map_mul,Matrix.map_mul,h.factors]
  exact congrArg (fun M => M * d.U.map g) (Matrix.ext fun b j => h (.inr (.inl (b,j))))

theorem graphs (h : Agree c d f g) :
    z.1.1.map f = z'.1.1.map g ∧ w.1.1.map f = w'.1.1.map g := by
  have left : z.1.1.map f = z'.1.1.map g := Matrix.ext fun b j => h (.inl (.inl (b,j)))
  have e := h.difference
  rw [Matrix.map_sub f (map_sub f),Matrix.map_sub g (map_sub g),left] at e
  exact ⟨left,sub_left_inj.mp e⟩

theorem delta (h : Agree c d f g) (i : ι) :
    f ∘ (z.1.2 i - w.1.2 i) = g ∘ (z'.1.2 i - w'.1.2 i) := by
  funext j
  by_cases hi : i ∈ S
  · simp [c.shared i hi,d.shared i hi]
  exact h (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨i,hi⟩,j⟩)))))))

theorem second_marks (h : Agree c d f g) (i : ι) : f ∘ w.2.1 i = g ∘ w'.2.1 i := by
  by_cases hi : i ∈ S
  · apply kernel_unique (c.U.map f)
    · intro j t
      rw [map_apply,c.factor.pivot]
      split <;> simp
    · funext r
      rw [← f.map_mulVec,c.kernel ⟨i,hi⟩]
      exact map_zero f
    · rw [h.factors]
      funext r
      rw [← g.map_mulVec,d.kernel ⟨i,hi⟩]
      exact map_zero g
    exact fun j hj => h (.inr (.inr (.inr (.inl (⟨i,hi⟩,⟨j,hj⟩)))))
  exact funext fun j => h (.inr (.inr (.inr (.inr (.inr (.inl (⟨i,hi⟩,j)))))))

theorem first_marks (h : Agree c d f g) (i : ι) : f ∘ z.2.1 i = g ∘ z'.2.1 i := by
  have upper : (z.2.2.1 i).map f = (z'.2.2.1 i).map g :=
    Matrix.ext fun t j => h (.inl (.inr (.inr ⟨i,t,j⟩)))
  funext t
  rw [c.mark_equation,d.mark_equation,Function.comp_apply,Function.comp_apply,
    Pi.sub_apply,Pi.sub_apply,map_sub,map_sub,f.map_mulVec,g.map_mulVec,upper,h.delta]
  exact congrArg (fun x => x - _) (congrFun (h.second_marks i) t)

theorem first_tails (h : Agree c d f g) (i : ι) :
    (z.2.2.2 i).map f = (z'.2.2.2 i).map g := by
  by_cases hi : i ∈ S
  · exact Matrix.ext fun b j => h (.inr (.inr (.inr (.inr (.inl ⟨⟨i,hi⟩,b,j⟩)))))
  refine tail_unique (L:=L) (β:=β) (γ:=Fin (Fintype.card β - a i)) _ _ (⇑f ∘ (z.1.2 i - w.1.2 i)) ?h (p ⟨i,hi⟩) ?_ ?_
  rotate_left
  · exact (map_ne_zero_iff f f.injective).mpr (c.pivot ⟨i,hi⟩)
  · exact fun b j hj => h (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨⟨i,hi⟩,b,⟨j,hj⟩⟩)))))))
  · funext b
    rw [← f.map_mulVec,← Boundary.graph_difference c.same,f.map_mulVec,h.difference,
      h.second_marks,h.delta,← g.map_mulVec,← g.map_mulVec,Boundary.graph_difference d.same]

theorem first (h : Agree c d f g) : sourceMap f z = sourceMap g z' := by
  refine Prod.ext (Prod.ext h.graphs.1 ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i => funext fun j => h (.inl (.inr (.inl ⟨i,j⟩)))
  · exact funext h.first_marks
  · exact funext fun i => Matrix.ext fun t j => h (.inl (.inr (.inr ⟨i,t,j⟩)))
  exact funext h.first_tails

theorem target (h : Agree c d f g) (j : TgtIdx α β a) :
    f (values z j) = g (values z' j) := by
  have eq := congrArg (fun u => tEquiv (a:=a) (forget u)) h.first
  rw [forget_sourceMap,forget_sourceMap,Descent.tEquiv_targetMap,Descent.tEquiv_targetMap] at eq
  exact congrFun eq j

end Agree
end Schubert.Pair
