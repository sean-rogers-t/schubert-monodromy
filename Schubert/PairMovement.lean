module

public import Schubert.PairExceptional

@[expose] public section

/-!
# Transport along independent parameter tuples

The parametrization is defined at every algebraically independent
tuple, with no choice of a new pivot after leaving the initial point.
It preserves incidence, distinctness, and independence of the target.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap

variable {K α β ι : Type} [Field K] [Fintype β] {a : ι → ℕ}

def decode (u : Index α β a → K) : SFrame K α β a × SFrame K α β a :=
  ((sEquiv (a:=a)).symm (u ∘ Sum.inl),(sEquiv (a:=a)).symm (u ∘ Sum.inr))

theorem decode_code (z w : SFrame K α β a) : decode (code z w) = (z,w) := rfl

theorem code_decode (u : Index α β a → K) :
    code (decode u).1 (decode u).2 = u := by
  funext i
  cases i with
  | inl t => exact congrFun (entries_unflatten (a:=a) (u ∘ Sum.inl)) t
  | inr t => exact congrFun (entries_unflatten (a:=a) (u ∘ Sum.inr)) t

variable [Fintype α] {z w z' w' : SFrame K α β a}

omit [Fintype α] in
theorem same_code {L : Type} [Field L] {f g : K →+* L}
    (hc : ∀ i, f (code z w i) = g (code z' w' i)) :
    sourceMap f z = sourceMap g z' ∧ sourceMap f w = sourceMap g w' := by
  refine ⟨entries_injective (a:=a) ?_,entries_injective (a:=a) ?_⟩
  · funext j
    rw [Sheets.entry_map,Sheets.entry_map]
    exact hc (.inl j)
  · funext j
    rw [Sheets.entry_map,Sheets.entry_map]
    exact hc (.inr j)

variable [CharZero K]

theorem transfer {L : Type} [Field L] {f g : K →+* L}
    (hz : AlgebraicIndependent ℚ (values z))
    (same : forget z = forget w) (ne : w.1.1 ≠ z.1.1)
    (hc : ∀ i, f (code z w i) = g (code z' w' i)) :
    AlgebraicIndependent ℚ (values z') ∧ forget z' = forget w' ∧ w'.1.1 ≠ z'.1.1 := by
  have : CharZero L := ⟨fun m n he => Nat.cast_injective (R:=K) (f.injective (by rw [map_natCast,map_natCast,he]))⟩
  let F : K →ₐ[ℚ] L := { f with commutes' := f.map_rat_algebraMap }
  let G : K →ₐ[ℚ] L := { g with commutes' := g.map_rat_algebraMap }
  obtain ⟨left,right⟩ := same_code hc
  have eval {u v : SFrame K α β a} (eq : sourceMap f u = sourceMap g v) :
      F ∘ values u = G ∘ values v := by
    have val := congrArg (fun h => tEquiv (a:=a) (forget h)) eq
    rw [forget_sourceMap,forget_sourceMap,Descent.tEquiv_targetMap,Descent.tEquiv_targetMap] at val
    exact val
  have first := eval left
  refine ⟨AlgebraicIndependent.of_comp G (first ▸ hz.map (f:=F) F.injective.injOn),?_,?_⟩
  · apply (tEquiv (a:=a)).injective
    funext j
    apply G.injective
    have e : G ∘ values z' = G ∘ values w' := by
      rw [← first,← eval right,values,values,same]
    exact congrFun e j
  · intro h
    apply ne
    apply Matrix.map_injective f.injective
    have l : z.1.1.map f = z'.1.1.map g := congrArg (fun v => v.1.1) left
    have r : w.1.1.map f = w'.1.1.map g := congrArg (fun v => v.1.1) right
    change w.1.1.map f = z.1.1.map f
    rw [l,r,h]

variable [DecidableEq α] {J : Finset α} {S : Finset ι} {p : Pivot β a S}
  {c : Chart z w J S p} {d : Chart z' w' J S p}

namespace Chart

def move (hc : AlgebraicIndependent ℚ c.parameters)
    (x : Slots J S p → K) (hx : AlgebraicIndependent ℚ x) :=
  decode (a:=a) (transport hc hx ∘ c.rational ℚ)

theorem endpoints (hc : AlgebraicIndependent ℚ c.parameters)
    (hd : AlgebraicIndependent ℚ d.parameters) :
    move hc d.parameters hd = (z',w') := by
  rw [move,match_code hc hd,decode_code]

theorem moving (hc : AlgebraicIndependent ℚ c.parameters)
    (x : Slots J S p → K) (hx : AlgebraicIndependent ℚ x)
    (hz : AlgebraicIndependent ℚ (values z)) (ne : w.1.1 ≠ z.1.1) :
    let P := move hc x hx
    AlgebraicIndependent ℚ (values P.1) ∧ forget P.1 = forget P.2 ∧ P.2.1.1 ≠ P.1.1.1 := by
  obtain ⟨L,_,f,g,_,agree⟩ := transport_common hc hx
  apply transfer (f:=f) (g:=g) hz c.same ne
  intro i
  rw [move,code_decode]
  exact agree (c.rational ℚ i)

end Chart
end Schubert.Pair
