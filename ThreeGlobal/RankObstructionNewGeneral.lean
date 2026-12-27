module

public import ThreeGlobal.RankObstructionNewClean

/-!
# Every stable interval in a general family is general

Perturb an interval together with its ambient family. If it has a
proper cut after perturbation, apply induction in both smaller
intervals. The second perturbation leaves the first interval unchanged.
Field conjugacy transfers the resulting assertion to the original family.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

open ThreePlane.Frame

theorem Simple.shifted (s : Simple w M A B) (σ : L ≃ₐ[K] L) :
    Simple w (twist σ M) (shift σ A) (shift σ B) := by
  have ab := shift_mono σ s.lt.le
  refine ⟨s.low.shifted σ,s.high.shifted σ,lt_of_le_of_ne ab ?_,?_⟩
  · intro eq
    exact s.lt.ne (by rw [← shift_back σ A,eq,shift_back])
  intro T t l r
  have c := t.shifted σ.symm
  rw [untwist] at c
  have lo := shift_mono σ.symm l
  have hi := shift_mono σ.symm r
  rw [shift_back] at lo hi
  rcases s.cover _ c lo hi with e|e
  · left
    exact (shift_back σ.symm T).symm.trans (congrArg (shift σ) e)
  right
  exact (shift_back σ.symm T).symm.trans (congrArg (shift σ) e)

theorem Universal.shifted (h : Universal K M A B) (σ : L ≃ₐ[K] L) :
    Universal K (twist σ M) (shift σ A) (shift σ B) := by
  obtain ⟨d,P,Y,hi,g⟩ := h
  refine ⟨d,twist σ P,twistMap σ Y,hi.map (f := σ.toAlgHom) σ.injective.injOn,
    g.mod.twisted σ,?_,?_,?_⟩
  · intro v x
    apply (mem_conjugatePlane _ _ _).mpr
    change σ.symm ∘ ((Y v).map σ *ᵥ x) ∈ _
    rw [back_vec]
    exact g.land _ _
  · intro v x hx
    have e := (mem_conjugatePlane σ (A v) _).mp hx
    change σ.symm ∘ ((Y v).map σ *ᵥ x) ∈ _ at e
    rw [back_vec] at e
    have k := g.inj _ _ e
    funext j
    exact σ.symm.injective ((congrFun k j).trans (map_zero _).symm)
  intro v x hx
  obtain ⟨z,hz⟩ := g.onto v _ ((mem_conjugatePlane _ _ _).mp hx)
  refine ⟨σ ∘ z,(mem_conjugatePlane _ _ _).mpr ?_⟩
  have f : σ.symm ∘ σ ∘ z = z := funext fun _ => σ.symm_apply_apply _
  change σ.symm ∘ (x - (Y v).map σ *ᵥ (σ ∘ z)) ∈ A v
  rw [show ∀ u v : Fin _ → L, σ.symm ∘ (u - v) = σ.symm ∘ u - σ.symm ∘ v from
    fun u v => funext fun i => map_sub σ.symm (u i) (v i),back_vec,f]
  exact hz

variable [Fintype ι] [IsAlgClosed L]

theorem Semistable.transfer {N : Family a L} (s : Semistable w M)
    (h : AlgebraicIndependent K (values M)) (k : AlgebraicIndependent K (values N)) :
    Semistable w N := by
  obtain ⟨σ,rfl⟩ := match_families h k
  exact s.twisted σ

theorem clean_exists (big : Cardinal.aleph0 ≤ Algebra.trdeg K L)
    {M : Family a L} {A B : Subspaces a L} (h : AlgebraicIndependent K (values M))
    (s : Semistable w M) (u : Cut w M A) (v : Cut w M B) (ab : A ≤ B) :
    ∃ W, Window A B W ∧ AlgebraicIndependent K (values (M + W)) ∧ Clean K w (M + W) A B := by
  classical
  obtain ⟨b,P,⟨g⟩⟩ := quotient_piece u.keep v.keep ab
  obtain ⟨W,win,hw,f⟩ := g.generalize big h
  by_cases e : ∀ I, Cut w (M + W) I → A ≤ I → I ≤ B → I = A ∨ I = B
  · refine ⟨W,win,hw,?_⟩
    intro U V lo hi t
    obtain a|a := e U t.low lo (t.lt.le.trans hi)
    · obtain z|z := e V t.high (lo.trans t.lt.le) hi
      · exact (t.lt.not_ge (z.le.trans lo)).elim
      rwa [a,z]
    exact (t.lt.not_ge (hi.trans a.ge)).elim
  push Not at e
  obtain ⟨I,ci,ai,ib,ne,ne'⟩ := e
  have l₁ := length_strict ai (Ne.symm ne)
  have l₂ := length_strict ib ne'
  have au : Cut w (M + W) A := ⟨win.keep_low le_rfl u.keep,u.zero⟩
  have bv : Cut w (M + W) B := ⟨win.keep_high le_rfl v.keep,v.zero⟩
  obtain ⟨U,wu,hu,gu⟩ := clean_exists big hw (s.transfer h hw) au ci ai
  have ic : Cut w (M + W + U) I := ⟨wu.keep_high le_rfl ci.keep,ci.zero⟩
  have bb : Cut w (M + W + U) B := ⟨wu.keep_high ib bv.keep,bv.zero⟩
  obtain ⟨V,wv,hv,gv⟩ := clean_exists big hu (s.transfer h hu) ic bb ib
  have tot := wu.add wv ai ib
  refine ⟨W + (U + V),?_,by rw [← add_assoc,← add_assoc]; exact hv,?_⟩
  · refine ⟨fun e x hx => ?_,fun e x => ?_⟩
    · rw [Pi.add_apply,add_mulVec,win.1 e x hx,tot.1 e x hx,add_zero]
    rw [Pi.add_apply,add_mulVec]
    exact (B _).add_mem (win.2 e x) (tot.2 e x)
  rw [← add_assoc,← add_assoc]
  have gu' := gu.of_quotient (Z := V) (by
    intro e x hx
    rw [wv.1 e x hx]
    exact (A _).zero_mem)
  exact gu'.extend gv (s.transfer h hv) ⟨wv.keep_low le_rfl ic.keep,ic.zero⟩ ai ib
termination_by length B - length A
decreasing_by all_goals omega

theorem Simple.universal (s : Simple w M A B) (big : Cardinal.aleph0 ≤ Algebra.trdeg K L)
    (hi : AlgebraicIndependent K (values M)) (m : Semistable w M) :
    Universal K M A B := by
  obtain ⟨W,_,hw,t⟩ := clean_exists big hi m (Cut.bot _ _) m.top bot_le
  obtain ⟨σ,k⟩ := match_families hi hw
  rw [← k] at t
  have d := (t _ _ bot_le le_top (s.shifted σ)).shifted σ.symm
  rwa [untwist,shift_back,shift_back] at d

end ThreePlane.Exchange.Obstruction
