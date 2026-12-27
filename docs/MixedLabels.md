# Finding an inertia element inside a component

The key result is [vertical_exists](../ThreeGlobal/BranchExposed.lean). Suppose a solution $H$ can move while a mark $T$ stays fixed, both solving balanced subobject problems for the same independent arrows. Under four Euler equalities, **some divisorial inertia element of the original affine arrow space** fixes $T$ and moves $H$. It need not reproduce the entire prescribed permutation. All fields below have characteristic zero and the constants are algebraically closed.

The application is to a complete component of the nearest graph. Choose $T$ to represent the component. A group element carrying $H$ to any neighbor fixes $T$. [VerticalExists.in_clique](../ThreeGlobal/BranchVertical.lean) then finds a divisorial generator moving $H$ within its own component. All moved pairs have the same displacement, so this generator lies over the identity on the entire component set. Its [consistent signs](BranchLean.md) suffice for [recursive classification](RecursionLean.md). It may interchange several pairs.

## The marked coordinates

Set $U=V/T$, $I=H\cap T$ and $J=(H+T)/T$. With $R=T/I$, $S=U/J$, the conditions are
$$
 \langle I,J\rangle=\langle I,S\rangle
 =\langle R,J\rangle=\langle R,S\rangle=0,
$$
where a letter inside a pairing denotes its dimension vector. Use [the construction with the Euler table](../ThreeGlobal/BranchClique.lean) even if some other map to the component set was used before. Equality of marks induces precisely the same equivalence on the solutions. Both the collapsed transformation and the transformation via neighboring faces are covered.

Use a fixed chart for $T$. Its graph, the diagonal arrows $M$ on $T$ and $N$ on $U$, and the extension arrows $B$ are independent parameters. There are two possibilities in [horizontal_label](../ThreeGlobal/BranchLabelRationalPacket.lean).

* If $H$ moves over the algebraic closure of the diagonal field, generation by affine inertia on the remaining free variables supplies the motion. In this case the diagonal differential for forgetting the mark is already invertible.
* Otherwise the chart coordinates of $H$ are rational in the remaining variables over the algebraic closure of the diagonal field. Pick a coordinate moved at fixed $T$. Its reduced rational expression, with a nonzero denominator coefficient normalized to one, has some coefficient $z$ moved by this motion. Uniqueness ensures that the joint stabilizer of $T,H$ fixes $z$. This gives an algebraic label for which a branch on the diagonal space can be used. See [the coefficient argument](../ThreeGlobal/BranchLabelRationalSelected.lean).

In the second case choose fixed gauges for $I$ and $J$. The remaining datum for $H$ is a graph $F:J\to R$. The [graph calculation](../ThreeGlobal/BranchSplit.lean) fixes one corner of $B$ by
$$
                   B_{21}=F N_{11}-M_{22}F
$$
with the appropriate source and target at each arrow. Keep the two marked diagonal charts, the entries of $F$, the three other corners and the chart coordinates of $T$. They recover every ambient arrow. Their number equals the number of ambient entries, by balance and
$\langle I,R\rangle+\langle J,S\rangle+\langle J,R\rangle=0$.
Consequently they are jointly independent. The joint stabilizer condition puts $z$ in the rational field of these entries. It is algebraic over the diagonal field, so pure transcendence removes every extra parameter beyond the two marked diagonal charts. This is [PacketChart.exposed](../ThreeGlobal/BranchExposed.lean). It works in any of the allowed constant gauges, including those needed at specialization.

## A divisor that survives forgetting the mark

The issue is that the chart projection remembering $T$ can itself ramify. A branch for a label in a marked problem alone would give no guarantee that inertia fixes $T$ after projection.

Take an affine place of the diagonal parameters with inertia moving $z$. In the two incidence charts the labels are rational, and the corresponding generic points have identical diagonal arrow families and the same reduction but different labels. The steps below ensure this argument does not infer genericity of two subquotients merely from genericity of the individual ambient families.

1. [Refine the center](../ThreeGlobal/BranchLabelRefine.lean). Choose integral charts for the cuts. Retain the valuation ring of the algebraic entries of the diagonal problem. In the ring obtained by adjoining the chart parameters, refine the initial center to one whose contraction to the polynomial ring of the free slots has height at most one. The proof uses going down over the normal polynomial ring and keeps the center on the algebraic entries. This permits transcendental chart parameters.
2. [Take two lifts](../ThreeGlobal/BranchLabelTensor.lean). Extend the residue embedding, then use the two embeddings of the valuation ring, the ordinary one and the one twisted by the inertia element. Take a minimal prime in the tensor product under the common residue point. Flatness over the valuation ring keeps both copies injective. The resulting generic tuples still have different labels and agree on the underlying diagonal arrows.
3. [Compare mixed points](../ThreeGlobal/BranchLabelCommon.lean). Combine the restriction entries of one chart tuple with the graph, extension and quotient entries of the other, in both charts. Interpolate from that start to each endpoint. The two diagonal arrow paths agree identically. At a generic start a separable polynomial for the rational label has a simple root there. It determines the same label along both paths, contrary to their endpoint values. Hence this mixed tuple is dependent. Its ideal of relations lies in that of the common residue tuple, so height at most one forces equality. This argument applies with the choices interchanged in either chart.
4. Each of the four projected pairs of diagonal subquotients is therefore separately generic at the residue point. The Euler conditions and the differential tests on the marked charts give perpendicularity for each pair. Passing through the two short exact sequences gives perpendicularity of the full diagonal blocks. Thus the differential for forgetting $T$ is invertible there.
5. [Lift the motion](../ThreeGlobal/BranchLabelLift.lean) through the free coordinates and forget the mark with this differential test. The affine divisorial inertia element fixes the mark and acts nontrivially on the label. It must move the original point since the joint stabilizer fixes the label.

This proof uses the marked rational label and the mixed chart calculation in place of the diagonal-coordinate argument in [Recursive, §5](Recursive.md). The [consumer](../checks/ThreeGlobalRaw.lean) checks the final action on subspaces with independent flag coordinates. The mathematical reviews separately examined the choice of place, the use of height one and the implication from moving a label to moving a point. None of this rules out synchronization between different components.
