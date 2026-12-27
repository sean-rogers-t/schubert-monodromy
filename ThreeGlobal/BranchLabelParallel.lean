module

public import ThreeGlobal.BranchLabelChart

/-!
# Both diagonal blocks are retained on arbitrary charts
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


theorem parallel_merge (x y : g.Slot → L)
    (e : aeval x ∘ g.polynomials = aeval y ∘ g.polynomials) :
    Parallel g.polynomials x y (g.merge x y) := by
  rw [g.eval_outer,g.eval_outer] at e
  have eq : g.outer x = g.outer y := funext fun b => Matrix.ext fun i j =>
    congrFun e ⟨b,i,j⟩
  let z := g.merge x y
  intro t
  rw [g.eval_outer,g.eval_outer]
  apply congrArg values
  funext b
  let s := armSource b
  let u := armTarget b
  let M := g.framed x b
  have m : M = g.framed y b := by unfold M framed; rw [eq]
  have hY := g.kept y b
  rw [← m] at hY
  have w := glue_parallel M _ _ _ _ (g.kept x b) hY t
  have h : split (g.gr y s) (g.gr y u) M = g.parts y b := by
    rw [m]
    exact g.extract y b
  have h' : split (g.gr x s) (g.gr x u) M = g.parts x b := g.extract x b
  rw [h',h] at w
  have same {V : Type} [AddCommGroup V] [Module L V] (v : V) :
      line v v t = v := by rw [line,sub_self,smul_zero,add_zero]
  have l : g.gr (line z x t) = g.gr x := funext fun v => same (g.gr x v)
  have r : g.gr (line z y t) = fun v => line (g.gr x v) (g.gr y v) t := rfl
  have bx : (g.parts x b).B = M.toBlocks₁₂ :=
    (congrArg Blocks.B h').symm
  have by' : (g.parts y b).B = M.toBlocks₁₂ :=
    (congrArg Blocks.B h).symm
  have a : g.parts (line z x t) b =
      { U := line (g.parts y b).U (g.parts x b).U t
        W := (g.parts x b).W
        B := M.toBlocks₁₂ } := by
    apply Blocks.ext
    · exact (same (g.parts x b).B).trans bx
    · rfl
    exact same (g.parts x b).W
  have c : g.parts (line z y t) b =
      { U := (g.parts y b).U
        W := line (g.parts x b).W (g.parts y b).W t
        B := M.toBlocks₁₂ } := by
    apply Blocks.ext
    · change line (g.parts x b).B (g.parts y b).B t = _
      rw [bx,by',same]
    · exact same (g.parts y b).U
    rfl
  change g.outer (line z x t) b = g.outer (line z y t) b
  simp only [outer,l,r,a,c]
  exact congrArg ((g.gauge s).unarrow (g.gauge u)) w

/-- The diagonal block on the subobject (true) or quotient (false). -/
def size : Bool → ArmVertex ι n → ℕ
  | true => fun v => Fintype.card (g.Dom v)
  | false => fun v => Fintype.card (g.Cod v)

def pick : (w : Bool) → Index (g.size w) → g.Slot
  | true, ⟨b,i,k⟩ => .inr ⟨b,.inl
    ((Fintype.equivFin (g.Dom _)).symm i,(Fintype.equivFin (g.Dom _)).symm k)⟩
  | false, ⟨b,i,k⟩ => .inr ⟨b,.inr (.inl
    ((Fintype.equivFin (g.Cod _)).symm i,(Fintype.equivFin (g.Cod _)).symm k))⟩

theorem pick_injective (w : Bool) : Function.Injective (g.pick w) := by
  rintro ⟨b,i,k⟩ ⟨c,l,m⟩ eq
  cases w <;> simp only [pick,Sum.inr.injEq,Sigma.mk.injEq] at eq <;>
    obtain ⟨rfl,h⟩ := eq <;>
    simp only [heq_eq_eq,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨hi,hk⟩ := h <;>
    have e : i = l := Equiv.injective _ hi <;>
    have f : k = m := Equiv.injective _ hk <;> rw [e,f]

variable [Algebra K R]

theorem supported (j ρ : R →ₐ[K] L) (w : Bool) :
    Supported g.polynomials j ρ (g.pick w) := by
  refine ⟨g.pick_injective w,?_⟩
  intro x y same red
  cases w
  · refine ⟨g.merge x y,?_,?_,?_⟩
    · rw [g.merge_map]
      exact g.parallel_merge _ _ same
    · rw [g.merge_map,← red,g.merge_self]
    funext ⟨b,i,k⟩
    rfl
  refine ⟨g.merge y x,?_,?_,?_⟩
  · rw [g.merge_map]
    exact fun t => (g.parallel_merge _ _ same.symm t).symm
  · rw [g.merge_map,← red,g.merge_self]
  funext ⟨b,i,k⟩
  rfl

end Block.Chart

end ThreePlane.Exchange
