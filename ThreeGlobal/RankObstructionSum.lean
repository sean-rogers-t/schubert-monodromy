module

public import ThreeGlobal.RankObstructionVelocity
public import ThreeGlobal.RankObstructionPair
public import ThreeGlobal.RankObstructionBlocks
import ThreeGlobal.ExchangeExampleData

/-!
# Independent direct sums of isotropic Schur families

Varying the summands fills exactly the diagonal blocks. All other
variations are provided by changes of bases.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

open Cardinal

variable {K : Type} [Field K] [Algebra K L] {m : ℕ}

def copies (M : Fin m → Family a L) (i : Fin m × Index a) : L := values (M i.1) i.2

private theorem copies_single {M : Fin m → Family a L} (h : AlgebraicIndependent K (copies M))
    (i : Fin m) : AlgebraicIndependent K (values (M i)) :=
  h.comp (fun t => (i,t)) (fun _ _ eq => congrArg Prod.snd eq)

private theorem copies_pair {M : Fin m → Family a L} (h : AlgebraicIndependent K (copies M))
    (i j : Fin m) (ne : i ≠ j) :
    AlgebraicIndependent K (Sum.elim (values (M i)) (values (M j))) := by
  let f : Index a ⊕ Index a → Fin m × Index a := Sum.elim (Prod.mk i) (Prod.mk j)
  have hf : Function.Injective f := by
    rintro (u|u) (v|v) eq <;> simp [f,ne,Ne.symm ne] at eq ⊢ <;> assumption
  have eq : Sum.elim (values (M i)) (values (M j)) = copies M ∘ f := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact h.comp _ hf

private theorem many_velocity {M : Fin m → Family a L} (U : Family (multiple m a) L)
    (D : Derivation K L L) (X : Fin m → Fin m → VertexMaps a a L)
    (diag : ∀ i e, (M i e).map D = block i i (U e))
    (xz : ∀ i, X i i = 0)
    (other : ∀ i j, i ≠ j → ∀ e, delta (M j) (M i) (X i j) e = block i j (U e)) :
    ∃ Y : VertexMaps (multiple m a) (multiple m a) L,
      ∀ e, (many M e).map D + delta (many M) (many M) Y e = U e := by
  let Y : VertexMaps (multiple m a) (multiple m a) L := fun v =>
    assemble (fun i j => X i j v)
  refine ⟨Y,fun e => block_ext (m := m) (k := m) (r := a (armTarget e))
    (s := a (armSource e)) ?_⟩
  intro i j
  change block i j ((many M e).map D) + (block i j (Y (armTarget e) * many M e) -
    block i j (many M e * Y (armSource e))) = block i j (U e)
  unfold many
  dsimp only [Y,multiple]
  erw [block_map,block_stack,block_mul_stack,block_stack_mul]
  rw [block_assemble,block_assemble]
  by_cases h : i = j
  · subst j
    simp [xz,diag]
  rw [ite_eq_right h,Matrix.map_zero _ (map_zero D), zero_add]
  exact other i j h e

variable [CharZero K] [Fintype ι] [IsAlgClosed L]

theorem many_general (big : ℵ₀ ≤ Algebra.trdeg K L) {P : Family a L}
    (ha : Live a) (hs : Schur P) (hq : euler (asInt a) (asInt a) = 0)
    (hp : General K P) {M : Fin m → Family a L} (hi : AlgebraicIndependent K (copies M)) :
    General K (many M) := by
  classical
  let : Fintype (Index a) := Fintype.ofFinite _
  apply general_of_velocity big
  intro U
  let B (i j : Fin m) : Family a L := fun e => block i j (U e)
  obtain ⟨D,hD⟩ := Four.Data.independent_iff.mp hi (fun i => values (B i.1 i.1) i.2)
  have diag (i e) : (M i e).map D = block i i (U e) := by
    ext r s
    exact hD (i,⟨e,r,s⟩)
  have aux (i j : Fin m) :
      ∃ X : VertexMaps a a L, (i = j → X = 0) ∧
        (i ≠ j → delta (M j) (M i) X = B i j) := by
    by_cases h : i = j
    · exact ⟨0,fun _ => rfl,fun e => False.elim (e h)⟩
    obtain ⟨X,hX⟩ := independent_pair big ha hs hq hp (copies_pair hi j i (Ne.symm h)) (B i j)
    exact ⟨X,fun e => False.elim (h e),fun _ => hX⟩
  choose X xz hx using aux
  exact ⟨D,many_velocity U D X diag (fun i => xz i i rfl)
    (fun i j h e => congrFun (hx i j h) e)⟩

theorem direct_sums (big : ℵ₀ ≤ Algebra.trdeg K L) {P : Family a L}
    (ha : Live a) (hs : Schur P) (hq : euler (asInt a) (asInt a) = 0)
    (hp : General K P) (m : ℕ) :
    ∃ M : Fin m → Family a L, General K (many M) ∧
      ∀ i, ∃ (g : Frames a L) (σ : L ≃ₐ[K] L), twist σ (rebase g P) = M i := by
  obtain ⟨x,hx⟩ := fresh (Fin m × Index a) big
  let M : Fin m → Family a L := fun i e => Matrix.of fun r s => x (i,⟨e,r,s⟩)
  have hi : AlgebraicIndependent K (copies M) := hx
  refine ⟨M,many_general big ha hs hq hp hi,fun i => ?_⟩
  obtain ⟨g,hg⟩ := hp
  exact ⟨g,match_families hg (copies_single hi i)⟩

end ThreePlane.Exchange.Obstruction
