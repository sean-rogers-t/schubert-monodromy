module

public import ThreeGlobal.ExchangeSimplifyRecognize
public import ThreeGlobal.ExchangeOpposite

/-!
# Interleaving dimension reduction with rectangle recognition

A hit is certified without invoking the reference solver. Each recursive
call either removes a dimension or peels a four-rectangle layer. When the
dimension test stops, the opposite-flag test handles the terminal cases.
The empty option means only that this shortcut has declined.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Compute Algorithm.Extension Wreath

abbrev PartialSolver := ℕ → ℕ → Partitions → Option Answer

def Correct (f : PartialSolver) : Prop :=
  ∀ {k m l a}, f k m l = some a → Compute.classify k m l = a

def detect (next miss : PartialSolver) (k m : ℕ) (l : Partitions) : Option Answer :=
  match peel k m l with
  | none => miss k m l
  | some p =>
    match next p.rows p.cols p.rest with
    | some (.positive d xs) =>
      some (.positive (d*(p.j+p.w).choose (min p.j p.w)) (xs ++ [(p.j+p.w,min p.j p.w)]))
    | _ => none

def probe : ℕ → PartialSolver
  | 0, _, _, _ => none
  | fuel+1, k, m, l =>
    match validate k m l with
    | some err => some (.invalid err)
    | none =>
      match step k m l with
      | .empty => some .zero
      | .next u v r => detect (probe fuel) (probe fuel) u v r
      | .stop => detect (probe fuel) oppositeProbe k m (l.map trim)

variable {next miss : PartialSolver} {k m j w fuel : ℕ} {l : Partitions}
  {d : ℕ} {xs : Levels}

theorem detect_correct (n : Correct next) (b : Correct miss) : Correct (detect next miss) := by
  intro k m l a h
  rw [detect] at h
  split at h
  · exact b h
  next p hp =>
    split at h
    next d xs hit =>
      cases h
      exact restore_positive (peel_sound hp) (n hit)
    contradiction

theorem probe_correct (fuel : ℕ) : Correct (probe fuel) := by
  induction fuel with
  | zero =>
    intro k m l a h
    contradiction
  | succ fuel ih =>
    intro k m l a h
    rw [probe] at h
    split at h
    next err he =>
      cases h
      exact (classify_invalid ..).mpr he
    next hv =>
      have v := (validate_iff_validInput ..).mp hv
      have spec := step_spec v
      split at h
      next e =>
        rw [e] at spec
        cases h
        exact spec
      next u w t e =>
        rw [e] at spec
        exact spec.2.2.symm.trans (detect_correct ih ih h)
      next =>
        exact (trim_eq v).symm.trans (detect_correct ih (fun hit => oppositeProbe_sound hit) h)

theorem probe_sound {a : Answer} (hit : probe fuel k m l = some a) :
    Compute.classify k m l = a := probe_correct fuel hit

private theorem trim_pad (l : List ℕ) (n : ℕ) :
    trim (l ++ List.replicate n 0) = trim l := by
  induction l with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,trim,ih]
  | cons x l ih =>
    rw [List.cons_append]
    dsimp only [trim]
    rw [ih]

theorem write_rows (v : ValidInput k m l) : write (rows k l) = l.map trim := by
  apply List.ext_getElem
  · simp [write]
  intro i _ hi
  have hi' : i < l.length := by simpa using hi
  let t : Fin l.length := ⟨i,hi'⟩
  change ((List.ofFn (fun j => List.ofFn (rows k l j))).map trim)[i]'(by simp [hi']) = _
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn]
  change trim (List.ofFn (rows k l t)) = trim (l.get t)
  rw [rows_ofFn t (v.1 _ (l.get_mem t)).1,trim_pad]

private theorem peel_rest {p : Peel} (hp : peel k m l = some p) :
    p.rest = remove p.rows p.cols p.j p.w l := by
  dsimp only [peel] at hp
  split at hp
  · cases hp
    rfl
  contradiction

theorem exact_peel (v : ValidInput k m l) (lo : 1 ≤ j) (hi : 1 ≤ w) :
    peel (k+(j+j)) (m+(w+w)) (added k m j w l) = some ⟨k,m,l,j,w⟩ := by
  obtain ⟨rest,_,hp⟩ := peel_complete v (List.Perm.refl (added k m j w l)) lo hi
  have eq : rest = l := by
    have e := peel_rest hp
    simpa only [remove,added,List.erase_cons_head] using e
  rw [eq] at hp
  exact hp

theorem probe_stretch (clean : l.map trim = l)
    (hit : probe fuel k m l = some (.positive d xs)) (lo : 1 ≤ j) (hi : 1 ≤ w) :
    probe (fuel+1) (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) =
      some (.positive (d*(j+w).choose (min j w)) (xs ++ [(j+w,min j w)])) := by
  have h := probe_sound hit
  have v := ((classify_positive ℚ ..).mp h).1
  rw [probe,(validate_iff_validInput ..).mpr (stretch_valid v j w)]
  simp only [stretch_step h lo hi,write_rows (valid_added v j w),trim_added hi,clean]
  rw [detect,exact_peel v lo hi]
  simp only [hit]

end ThreePlane.Exchange.Simplify
