module

public import ThreeGlobal.BranchBendStar

/-!
# Projector correction of arrow matrices and its relative differential
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

namespace Branch.Bend

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ}



variable {P Q : Changes ι n R} (s : ∀ v, Split (P v) (Q v))
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E)


variable {ar : ι → Arrows n L} {a : ι → Arrows n E} (x : Entry ι n → R)

def adjustedEntries : Entry ι n → R := fun u =>
  ((s (armSource u.1)).adjust (s (armTarget u.1)) (matrixOf (unpack x) u.1)) u.2.1 u.2.2

def change : ι → Arrows n L := unpack (j ∘ adjustedEntries s x)

theorem panel (ex : j ∘ x = entries ar) (b : ArmArrow ι n) :
    matrixOf (change s j x) b =
      ((s (armSource b)).map j).adjust ((s (armTarget b)).map j) (matrixOf ar b) := by
  have e : (matrixOf (unpack x) b).map j = matrixOf ar b := by
    ext i k
    have w := congrFun (entries_unpack x) ⟨b,i,k⟩
    exact (congrArg j w).trans (congrFun ex ⟨b,i,k⟩)
  rw [← e,← Split.adjust_map]
  ext i k
  exact congrFun (entries_unpack _) ⟨b,i,k⟩

theorem adjusted_stable (ex : j ∘ x = entries ar) (hp : ∀ v, P v * P v = P v)
    (h : preserved ar (imageAt P j)) :
    preserved (change s j x) (imageAt (adjusted s) j) := by
  intro b
  simp only [panel s j x ex,imageAt,adjusted,Split.corrected_map]
  apply Split.left_keeps _ _ _ _ (h b) <;> rw [← Matrix.map_mul,hp]

theorem original_stable (ex : j ∘ x = entries ar)
    (h : preserved ar (imageAt Q j)) :
    preserved (change s j x) (imageAt Q j) := by
  intro b
  rw [panel s j x ex]
  exact Split.right_keeps _ _ (h b)

theorem infinitesimal (ex : j ∘ x = entries ar) (hp : ∀ v, P v * P v = P v)
    (h : preserved ar (imageAt P j)) (k : preserved ar (imageAt Q j)) :
    ∀ b, deltaAt (change s j x) (velocity s j) b ∈
      stable ((imageAt (adjusted s) j ⊓ imageAt Q j) (armSource b))
        ((imageAt (adjusted s) j ⊔ imageAt Q j) (armTarget b)) := by
  intro b u hu
  simp only [Pi.sup_apply,Pi.inf_apply,imageAt,adjusted,Split.corrected_map] at hu ⊢
  rw [deltaAt,panel s j x ex,velocity,velocity]
  exact Split.differential _ _ (by rw [← Matrix.map_mul,hp])
    (by rw [← Matrix.map_mul,hp]) (h b) (k b) hu

theorem special (ey : ρ ∘ x = entries a) (hp : ∀ v, P v * P v = P v)
    (zero : ∀ v, ((s v).D * P v).map ρ = 0)
    (h : preserved a (imageAt P ρ)) (k : preserved a (imageAt Q ρ)) :
    ρ ∘ adjustedEntries s x = entries a := by
  rw [← entries_unpack (ρ ∘ adjustedEntries s x)]
  funext u
  change matrixOf (change s ρ x) u.1 u.2.1 u.2.2 = matrixOf a u.1 u.2.1 u.2.2
  rw [panel s ρ x ey,Split.unchanged _ _ (by rw [← Matrix.map_mul,hp])
    (by rw [← Matrix.map_mul,hp]) (h u.1) (k u.1)
    (Matrix.map_mul.symm.trans (zero _)) (Matrix.map_mul.symm.trans (zero _))]

end Branch.Bend

end ThreePlane.Exchange
