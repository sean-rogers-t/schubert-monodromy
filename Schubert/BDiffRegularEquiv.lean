module

public import Schubert.BDiffRegularTrace
public import Schubert.BDiffRegularSpace
public import Schubert.BDiffRegularFill
public import Schubert.BDiffBranch

@[expose] public section

/-!
# Reconstruction of holomorphic differentials from the trace

Pair a differential with each section of a least basis and take the trace.
The local tests at ordinary fibers, double sheets, and infinity characterize
the image exactly. Reconstructing a differential from the polynomial data
uses just the inverse of the ordinary evaluation matrix. Its entries at
the exceptional fibers are fixed by our convention for representatives.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} {C : Cover Y d}
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ}
    {F G : C.omega} {u v : ∀ i, poly (r i)}

theorem Trace.poly_unique (h : C.Trace f F.val (fun i => (u i).val))
    (k : C.Trace f F.val (fun i => (v i).val)) : u = v := by
  funext i
  apply poly_ext_off_finite C.finite_D
  intro b hb
  obtain ⟨a,ha⟩ := C.has_label hb
  exact (h b a ha i).trans (k b a ha i).symm

theorem Trace.omega_unique {B : Fin d → ℂ → ℂ} (h : C.Trace f F.val B)
    (k : C.Trace f G.val B) (hj : C.JetIndependent f) : F = G :=
  Subtype.ext (C.trace_unique hj ⟨F.property.1,F.property.2.1,h⟩
    ⟨G.property.1,G.property.2.1,k⟩)

namespace Least
variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

theorem of_poly (l : C.Least r f) (u : ∀ i, poly (r i)) :
    ∃ F : C.omega, C.Trace f F.val (fun i => (u i).val) := by
  obtain ⟨F,z,w,h⟩ := C.trace_exists l.jets (fun i => (u i).val)
  refine ⟨⟨F,z,w,?_,?_,?_⟩,h⟩
  · intro b hb
    exact (C.trace_regular l.mem l.jets h b hb).mp (fun i => (u i).property.1 b)
  · intro b hb
    apply (C.trace_branch l.mem l.jets h b hb).mp
    intro i
    exact ⟨_,((u i).property.1 b).comp_of_eq (analyticAt_const.fun_add analyticAt_id)
      (add_zero b),EventuallyEq.rfl⟩
  exact (C.trace_infty l.mem l.indep h).mp (fun i => (u i).property.2)

theorem of_omega (l : C.Least r f) (F : C.omega) :
    ∃ u : ∀ i, poly (r i), C.Trace f F.val (fun i => (u i).val) := by
  obtain ⟨B,h⟩ := C.values_exist f F.val
  obtain ⟨_,_,a,e,g⟩ := F.property
  have hu (i : Fin d) : ∃ u : poly (r i), ∀ b ∉ C.D, u.val b = B i b :=
    fill_poly C.finite_D (B i)
      (fun b hb => (C.trace_regular l.mem l.jets h b hb).mpr (a b hb) i)
      (fun b hb => (C.trace_branch l.mem l.jets h b hb).mpr (e b hb) i)
      ((C.trace_infty l.mem l.indep h).mpr g i)
  choose u he using hu
  refine ⟨u,fun b k hk i => ?_⟩
  exact (he i b (C.label_regular hk)).trans (h b k hk i)

/-- The inverse of the polynomial trace is linear by uniqueness on ordinary fibers. -/
def fromPoly (l : C.Least r f) : (∀ i, poly (r i)) →ₗ[ℂ] C.omega where
  toFun u := (l.of_poly u).choose
  map_add' u v := ((l.of_poly (u+v)).choose_spec).omega_unique
    ((l.of_poly u).choose_spec.add (l.of_poly v).choose_spec) l.jets
  map_smul' c u := ((l.of_poly (c • u)).choose_spec).omega_unique
    ((l.of_poly u).choose_spec.smul c) l.jets

theorem trace_fromPoly (l : C.Least r f) (u : ∀ i, poly (r i)) :
    C.Trace f (l.fromPoly u).val (fun i => (u i).val) :=
  (l.of_poly u).choose_spec

theorem fromPoly_bijective (l : C.Least r f) : Function.Bijective l.fromPoly := by
  constructor
  · intro u v he
    have h := l.trace_fromPoly u
    rw [he] at h
    exact h.poly_unique (l.trace_fromPoly v)
  intro F
  obtain ⟨u,h⟩ := l.of_omega F
  exact ⟨u,(l.trace_fromPoly u).omega_unique h l.jets⟩

theorem trace_equiv (l : C.Least r f) : Nonempty ((∀ i, poly (r i)) ≃ₗ[ℂ] C.omega) :=
  ⟨LinearEquiv.ofBijective l.fromPoly l.fromPoly_bijective⟩

end Least
end Schubert.BHol.Cover
