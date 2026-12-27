module

public import ThreeGlobal.ExchangeRecover

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {x : Ω}
    {R T : Setoid Ω} {H : Subgroup G}

/-- Stabilizer of the marked point. -/
def point (π : G →* Perm Ω) (x : Ω) : Subgroup G :=
  letI : MulAction G Ω := MulAction.compHom Ω π
  MulAction.stabilizer G x

theorem mem_point {g : G} : g ∈ point π x ↔ π g x = x := Iff.rfl

/-- Stabilizer of the class of the marked point. -/
def block (h : Invariant π R) (x : Ω) : Subgroup G where
  carrier := {g | R.r (π g x) x}
  one_mem' := by change R.r (π 1 x) x; rw [map_one]; exact R.refl x
  mul_mem' := by
    intro g t hg ht
    change R.r (π (g*t) x) x
    rw [map_mul,Perm.coe_mul,Function.comp_apply]
    exact R.trans ((h g _ _).mpr ht) hg
  inv_mem' := by
    intro g hg
    apply (h g (π g⁻¹ x) x).mp
    simpa using (show R.r x (π g x) from R.symm hg)

theorem mem_block (h : Invariant π R) {g : G} : g ∈ block h x ↔ R.r (π g x) x := Iff.rfl

theorem point_le (h : Invariant π R) (x : Ω) : point π x ≤ block h x := by
  intro g hg
  rw [mem_block,mem_point.mp hg]

theorem point_index (tr : ∀ a b, ∃ g, π g a = b) (x : Ω) :
    (point π x).index = Nat.card Ω := by
  let _ : MulAction G Ω := MulAction.compHom Ω π
  let _ : MulAction.IsPretransitive G Ω := ⟨tr⟩
  exact MulAction.index_stabilizer_of_transitive G x

theorem class_rel (tr : ∀ a b, ∃ g, π g a = b) (h : Invariant π R) (x : Ω) :
    (point π x).relIndex (block h x) = classSize R x := by
  let _ : MulAction G Ω := MulAction.compHom Ω π
  have eq : MulAction.orbit (block h x) x = {y | R.r x y} := by
    ext y
    constructor
    · rintro ⟨⟨g,hg⟩,rfl⟩
      exact R.symm ((mem_block h).mp hg)
    intro hy
    obtain ⟨g,rfl⟩ := tr x y
    exact ⟨⟨g,(mem_block h).mpr (R.symm hy)⟩,rfl⟩
  change (MulAction.stabilizer (block h x) x).index = _
  rw [MulAction.index_stabilizer,eq]
  rfl

theorem class_mul (tr : ∀ a b, ∃ g, π g a = b) (h : Invariant π R) (x : Ω) :
    classSize R x * (block h x).index = Nat.card Ω := by
  rw [← class_rel tr h,Subgroup.relIndex_mul_index (point_le h x),point_index tr]

end ThreePlane.Exchange.Wreath.Intervals
