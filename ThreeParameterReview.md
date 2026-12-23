# Review of the simultaneous flag parameter family

## Verdict

The proposed construction works as a mathematical argument for the actual
`Parametrized` in `ThreeBridge/Parameter.lean`. I reviewed the supplied
route against the source statements. This was an internal, nonblind
review. The full construction below is a mathematical deduction.
I separately formalized the unit detection step.

Write $B=K[x_{ijr}:j<r]$ for `CellRing`, $b$ for the height-one prime
and $R=B_b$. Assume characteristic zero, finitely many flags and
`Shape a n m`, in particular $n=k+m$ and total area $km$. For the
construction it suffices that there is one incidence point over $b$.
No bound on $k$ or criticality is used in this implication.

## Tests and ranks

Take **any** commutative local ring $A$ and homomorphism $v:B\to A$ with
$\ker(B\to A\to\kappa(A))=b$. Equivalently $v$ extends uniquely to a
local map $R\to A$. Require a `Plane A (Fin n) (Fin 0) m` satisfying
the entire equation ideal. By `equations_bot` this gives the row tests.
`raw_framing` in `Packed.lean` gives a frame $[X,Y]$ with the first
$k$ columns spanning the raw plane. Use `adapted_height_one` in
`PackedCell.lean` with exactly this $X$. Put $G_i$ equal to the lower
unitriangular cell matrix under $v$. Then for every flag there is a
$B_i\in\mathrm{GL}_k(A)$ such that

$$N_i=G_i^{-1}XB_i,\qquad (N_i)_{rj}=0\text{ for }r\ge p_{ij},
\qquad p_{ij}=m+j+1-a_i(j).$$

Indices start at zero. The inverse here is the adjugate by `cellMatrix_det`.
No common adapted basis for different flags is required.

The height hypothesis concerns the **residue** map. In each test one
may extend its own residue field by the independent upper entries and
algebraic closure in `GaugeField`. The strict lower coordinates retain
their kernel by injectivity. The mixed frame gives the same steps by
`cell_mixed_steps`, so `exact_ranks` applies to the reduced plane.
`residue_rank_eq` in `AdaptBasis.lean` compares ranks through the resulting
local field map. Pivot lifting uses the surjection to the residue field
and the vanishing of larger minors in $A$. The adapted matrices thus live
in $A$ even for tests with nilpotents, with no finite type, Noetherian,
flatness or residue field closure assumption.

## One domain

Use independent polynomial variables over $K$ for $[X,Y]$, each $B_i$,
the allowed entries of $N_i$ and each $n\times m$ block $U_i$.
The proposed independent blocks $C_i$ can all be replaced by $Y$.
Invert determinants of $[X,Y],B_i,V_i=[N_i,U_i]$. Then
$W_i=[XB_i,Y]=[X,Y]\operatorname{diag}(B_i,I_m)$ is invertible.
For $Z_i=W_i V_i^{-1}$ invert each leading principal determinant.

At any test as above set $U_i=G_i^{-1}Y$. Then $V_i=G_i^{-1}W_i$,
$Z_i=G_i$ and every indicated determinant is a unit. This verifies all
flags simultaneously. Keeping the original independent $C_i$ and
specializing them to $Y$ also works if their stated block determinants
are inverted.

Here is a Gauss factorization over arbitrary rings. Drop the index $i$.
For each $j$ use the square matrix $Q_j$ with rows $r\le j$ from $Z$
and all other rows from the identity. Its determinant is the leading
principal determinant through index $j$. Define $T e_j=Q_j^{-1} e_j$.
Rows $r>j$ show $T$ upper triangular, and rows $r\le j$ show $L=ZT$
lower unitriangular. Thus $T$ is invertible and $R'=T^{-1}$ upper
triangular (see `Matrix.blockTriangular_inv_of_blockTriangular`).
When $Z=G$ is lower unitriangular, $Q_j e_j=e_j$, hence $T=I$ and
$L=G$. These identities persist under arbitrary specialization.

Map the base variable indexed by $(i,j,r)$ to $L_i(r,j)$, since
`RowsCell.lean` places the column before the row in the variable index.
Now $L_i^{-1}XB_i=R'_i N_i$ is sparse. In row $r\ge p_{ij}$ only terms
indexed by $s\ge r$ can contribute, and their $N_i(s,j)$ vanish.
`AdaptedTo.rowCuts`, `cellRows_base` and `equations_bot` give the
entire equation ideal over the parameter ring. Finally localize at the
images of $B\setminus b$ to get $D$. Every test specialization extends,
because it recovers $v$ and those images have nonzero residue.

At least one test exists. Reduce either dual-number lift witnessing
`FlagBranch` to a field point over `specialMap`, using `special_ker`.
Alternatively generic positivity and properness give
`projection_surjective`, and the source stalk at any point over $b$
is a test. Thus the final localization maps to a nonzero ring.
It is a normal domain by localization of a polynomial ring over a field.
One can instead invert all polynomials sent to units in every such
evaluation. In that localization a fraction is a unit whenever its
numerator evaluates to units everywhere. This supplies the same
determinant units and the final base inverses successively.

The latter construction is `ThreePlane.Bridge.detector` in
`ThreeBridge/Detector.lean`. It quantifies over arbitrary families of
polynomial evaluations, with one nontrivial target required. The proof
uses $d\,j(s)=j(x)$ for a denominator $s$ and numerator $x$. If $d$
evaluates to units, then every test factors through $j$ and evaluates
$x$ to a unit too, so $x$ belongs to the inverted submonoid. This gives
the unit test for $d$ without assuming the tests jointly detect equality.
I compiled this module alone with the project Lean path, `-j1` and
`-DwarningAsError=true`, then imported it in a separate Lean process.
`#print axioms ThreePlane.Bridge.detector` returned only `propext`,
`Classical.choice` and `Quot.sound`.

## Stalk factorization

The frame $[X,Y]$ exhibits the quotient by the universal plane as
$D^m$, giving projectivity and rank $m$ at every prime. Use this direct
argument since `Grass.raw_iff` requires finite type over an algebraically
closed field. After specialization the raw span is the given raw plane
by `raw_matrix_map`, hence the planes agree by `Grass.raw_injective`.
The test maps $D\to A$ agree with the specified map on $R$ by
uniqueness of localization lifts.

This proves `Closed.Parameter` of `FactorClosed.lean` over **the local
base** $R$, with the rule precomposed by $B\to R$. Applying its
`IsLocalHom` requirement directly to $B$ would miss the tests. For
example both $x$ and $1-x$ are nonunits of $B$ and cannot both map to
nonunits of a local ring.

For `Bridge.Parametrized` use `Closed.points` over the original $B$ to
obtain $j:\operatorname{Spec}D\to X_{\rm inc}$. The map from the base
stalk to $D$ gives the required factorization of its projection
via `Spec.fromSpecStalk_eq'`. For any $x$ over $b$, use the canonical
source stalk morphism and its composite with the projection. Its closed
point maps to $b$, hence the resulting $B\to\mathcal O_{X_{\rm inc},x}$
has the required residue kernel. By `Closed.plane_cut` its plane is
a test. The resulting specialization through $D$ recovers both the
base map and plane, so `Closed.plane_map` and `Closed.plane_injective`
recover the actual morphism from the stalk. These maps all use the
same $D$ and $j$. No comparison of two separately constructed incidence
schemes, reduction of the source, or uniqueness of lifts to $D$ is needed.

The extra complement $Y$ handles empty flag input without choosing a
flag to certify rank. In fact empty flags or $n\le1$ give $B=K$ and
no height-one prime. The formulas also allow $k=0$ and $m=0$ with empty
determinant one. In either case the Grassmannian is a point and the
vertical branch hypothesis cannot hold.

## Scope

With $k\le3$, generic positivity, height one and `FlagBranch`,
`parameter_branch_swap` then gives a single transposition on the
unmarked geometric generic planes and surjectivity under `Twice`.
The normal domain deduced by `finite_normal_chart_of_family` concerns
the whole trait pullback. No assertion of global source normality,
existence of branch divisors, double transitivity or global generation
follows from this construction alone.
