# From divisorial inertia to derivatives at infinity

**Subsequent result.** [Duality and ordered pairs](ThreeDuality.md) extends the theorem to $\min(k,n-k)\le 3$ and proves that double transitivity suffices in every Grassmannian. This note describes the earlier step.

**26 December 2026 • Schubert monodromy • Internal proof note**

For a positive-degree Schubert problem on $\operatorname{Gr}(k,n)$ with
$k\leq 3$, let the flags vary independently over their big cells. Over
algebraically closed constants of characteristic zero, the Galois group
of the generic problem acts as the **full symmetric group** on the solution
planes and, equivalently, on the lifts to the unmarked incidence scheme.
[The Lean theorem](ThreeGlobal.lean) is `ThreePlane.Place.schubert_symmetric`.
It takes the partition conditions, dimension bound and existence of a
generic solution. No branch divisor, transitivity hypothesis or estimate
at infinity remains to be supplied.

The [incidence argument](ThreeBridge.md) shows that each divisorial inertia
element acts trivially or by one swap. Such swaps could a priori generate
several orbits. Here we prove that products of inertia elements can match
any automorphism on any finite list of coordinates. In particular they
connect the sheets. The key field argument is independent of the partitions.

## The field theorem and its hypotheses

Let $K$ be a field of characteristic zero, $A=K[x_1,\ldots,x_d]$,
$F=\operatorname{Frac} A$, and $E/F$ an algebraic Galois extension. Let
$\mathcal I$ be the union of all inertia groups at all prolongations of
height-one primes of $A$. Use the same definition by reduction maps as in
[the incidence proof](ThreeGlobal/Definition.lean). Put

$$
S=\{z\in E\mid z\text{ is integral over } A,\ \sigma z=z
             \text{ for every }\sigma\in\mathcal I\}.
$$

**Affine theorem, checked in Lean.** Each partial derivative $D_i$ extends to
$E$ and $D_i S\subseteq S$. The constants need not be algebraically closed.
This is [polynomial_affine_stability](ThreeGlobal/Infinity.lean). In particular
every ordered mixed derivative of an element of $S$ is integral and still
fixed by every inertia group. There is no bound on $d$ or on $[E:F]$.

**Descent, checked in Lean.** Assume $K$ is algebraically closed. If every
word of some fixed length in the $D_i$ annihilates $y$, then $y\in F$.
The bound may depend on $y$. The [scaled version](ThreeGlobal/Descent.lean)
converts a pole bound $m$ to length $m+1$.

**Infinity and fixed field, checked in Lean.** The construction
[`infinity_test`](ThreeGlobal/ScaledInfinity.lean) proves
[`InfinityTest`](ThreeGlobal/Infinity.lean) simultaneously for all
the partials on one normalization. The pole and separation tests hold
for every element integral over $A$, including those moved by inertia.
This part works over arbitrary characteristic-zero constants.
For algebraically closed $K$, the resulting
[`fixed_by_divisorial_inertia`](ThreeGlobal/ScaledInfinity.lean)
says precisely
$$
z\in F\quad\Longleftrightarrow\quad
\sigma z=z\ \text{for every }\sigma\in\mathcal I.
$$

In the flag application, $E$ is an algebraic closure of $F$.
[Finite Galois correspondence](ThreeGlobal/Fixed.lean) turns the fixed-field
theorem into [`flag_inertia_dense`](ThreeGlobal.lean). Agreement on the
[finitely many pivot entries](ThreeGlobal/Symmetry.lean) of each plane is
enough. The two permutation actions correspond under the same
[equivariant bijection](ThreeBridge/SchemeAction.lean).

## 1. How the affine theorem works

Fix a height-one localization $R$, let $B$ be its integral closure in $E$,
and choose a reduction $\psi:B\to\Omega$ over the closed point, with $\Omega$
algebraically closed of characteristic zero. The residue field of $R$ can
have positive transcendence degree. We never assume its derivations vanish.

### One place throughout

Suppose $H$ is a closed subgroup of $\operatorname{Gal}(E/F)$ and two
reductions agree on $B^H$. Given finitely many integral elements, take a
finite Galois extension containing them and let $J$ be the image of $H$
on this field. For any element $u$ in this stage integral over $R$, the sum
$\sum_{j\in J}ju$ is $H$-invariant. The two lists of multiplicative
characters obtained by translating the reductions by $J$ therefore have
identical sums. Independence of distinct multiplicative characters and
residue characteristic zero identify their multiplicities. One translate
matches the first reduction on the entire finite stage. These agreement
conditions are closed in the Krull topology, so compactness supplies a
single element of $H$ matching every integral element.

Taking $H=\operatorname{Gal}(E/M)$ gives the [lifting theorem](ThreeGlobal/Absolute.lean).
If $\tau$ preserves $\psi$ on $B\cap M$, then $\psi\tau=\psi h$ on $B$ for
some $h\in H$. Thus $\tau h^{-1}$ preserves the chosen reduction everywhere
and still agrees with $\tau$ on $M$. In particular, for $M=F(z)$ and $z$
fixed by this inertia group, every $\tau$ moving $z$ is detected by some
$x\in B\cap M$ with $\psi(\tau x)\ne\psi(x)$. The field $M$ can be nonnormal.

### Why squared differences appear

Let $z$ be integral and fixed by inertia. Put $M=F(z)$ and choose extensions
$\sigma_j$ of its distinct $F$-embeddings in $E$. Write $e$ for the inclusion.
For a derivation $D$ carrying $R$ into $B$, begin with the functional

$$
L(y)=\sum_j \bigl(a_jD(\sigma_j y)+b_j\sigma_j y\bigr),
\qquad a_j=1,\quad b_j=0.
$$

For $y\in B\cap M$ its trace belongs to $R$ by normality. Thus $L(y)$
belongs to $B$. For $j\ne e$, choose a separating $x$ as above, put
$q=\sigma_j x$, and replace $L(y)$ by

$$
L(x^2y)-2qL(xy)+q^2L(y).
$$

Integrality is preserved since the multipliers are integral. At index $i$
the new weights, with $c_i=\sigma_i x-q$, are

$$
a'_i=a_i c_i^2,\qquad
b'_i=b_i c_i^2+2a_i c_i D(\sigma_i x).
$$

Both weights vanish at $j$. Previously eliminated indices stay zero and
$\psi(a'_e)\ne0$. The square kills the Leibniz term that a single
difference would leave. Only the $a_i$ must themselves be integral.
The coefficients $q$ are outside the functional. We have made no assumption
about the integrality of $Dq$.

After eliminating all other indices, $L(z)-zL(1)=a_e D z\in B$. The
denominator $a_e$ can vary with the reduction. If $D z\notin B$, the
proper ideal $\{a\in B:a D z\in B\}$ lies in a maximal ideal. Its geometric
residue map contradicts the surviving denominator there. This proves the
[local theorem](ThreeGlobal/Trace.lean) using the [maximal-ideal test](ThreeGlobal/LocalTest.lean).

Finally, a polynomial partial preserves each $R$ by the quotient rule.
[Reassembly](ThreeGlobal/Reassemble.lean) tests the coefficients of the
minimal polynomial over $F$ at every such $R$. Any prime in a reduced
denominator would be seen at its principal height-one prime. Thus $Dz$
is integral over $A$. Equivariance of the extended partials proves the
[fixed-ring assertion](ThreeGlobal/AffineDerivative.lean).

## 2. From finite order to descent

The common kernel of the $D_i$ consists of elements algebraic over $K$.
Indeed, any $K$-derivation $D$ agrees with $\sum_i D(x_i)D_i$ on the
coordinates and hence on $E$ by separability. A transcendental element
admits a derivation taking value one there. Over algebraically closed
$K$ the common kernel is therefore $K$.

Induct on the length bound. If each $D_i y$ lies in $F$, then
$\sigma y-y$ is a common constant for every $\sigma\in\operatorname{Gal}(E/F)$.
It is fixed by $\sigma$. Its successive multiples describe the translates
of $y$ under the powers of $\sigma$. Since the orbit of $y$ is finite and
the characteristic is zero, the difference vanishes. This uses the finite
orbit of one element, even when $\sigma$ has infinite order. For general
inertia-fixed $z$, first multiply by a nonzero element of $A$ to clear
denominators and apply the result to that integral multiple.

## 3. A simultaneous construction at infinity

Take an indeterminate $T$ independent of $E$ and put
$$
\Omega=E(T),\qquad \gamma:E\hookrightarrow\Omega,\qquad
Y_i=T\gamma(x_i),\qquad B=K[T,Y_1,\ldots,Y_d].
$$
The [substitution](ThreeGlobal/ScaleInject.lean) is injective. In the
fraction field one recovers $x_i$ by dividing $Y_i$ by $T$. Use the
[height-one ring](ThreeGlobal/ScaleChart.lean)
$$
R=B_{(T)},\qquad H=\operatorname{Frac}(R)=F(T),\qquad
O=\{w\in\Omega\mid w\text{ is integral over }R\}.
$$
Here $R$ is also $K(Y_1,\ldots,Y_d)[T]_{(T)}$. A permissible denominator
is a polynomial in $T,Y$ **not divisible by $T$ in $B$**. For example,
$Y_i$ is permissible even though its image in $E[T]$ contains $T$.

Extend each $D_i$ coefficientwise to $E[T]$, then by the quotient rule
to $E(T)$. The [rescaled derivations](ThreeGlobal/ScaleDeriv.lean)
$\delta_i=T^{-1}D_i$ kill $T$, satisfy $\delta_iY_j=\mathbf1_{i=j}$
and preserve $R$. The following three arguments prove the remaining
clauses of the test.

### 3.1. Clearing a pole

For $y$ integral over $A$, take a monic relation $p(y)=0$ of degree $r$.
For each coefficient $c\in A$, some power $T^m\gamma c$ lies in $B$.
Choose a common $m$. The polynomial $T^m\gamma(p)$ now has coefficients
in $B$ and leading coefficient $T^m$. A root $z$ of a polynomial with
leading coefficient $a$ becomes integral after multiplication by $a$.
Indeed, for degree $r\ge 1$ multiply the equation by $a^{r-1}$ and
collect powers of $az$. Thus $T^m\gamma y\in O$. The
[Lean proof](ThreeGlobal/ScalePoles.lean) uses a lift of the same degree.
It does not choose a place above $(T)$.

### 3.2. Detecting zero in the full normalization

Suppose $0\ne y$ is integral over $A$ and $\gamma y\in TO$.
Every $\sigma\in\operatorname{Gal}(E/F)$ acts
[coefficientwise](ThreeGlobal/ScaleAction.lean) on $E(T)$, fixes $R$ and
preserves $O$. Therefore every conjugate of $y$ lies in $TO$ after
applying $\gamma$. The [product of the distinct conjugates](ThreeGlobal/ScaleOrbit.lean)
is a nonzero $c\in F$, integral over $A$ and hence in $A$. The orbit is
finite and nonempty even if the Galois group is infinite.

Since $\gamma c/T\in O\cap H=R$ by normality, we can write
$\gamma c\cdot f=Tg$ with $f,g\in B$ and $T\nmid f$. Choose $d$ and
$h\in B$ with $T^d\gamma c=h$. In $B$ this gives $hf=T^{d+1}g$.
Primality forces $T^{d+1}\mid h$, so $\gamma c=Tq$ with $q\in B$.
Only now pass to $E[T]$ and set $T=0$. The constant $c$ vanishes, a
contradiction. This [separation argument](ThreeGlobal/ScaleSeparation.lean)
does not presume that $f$ still has nonzero constant term in $E[T]$.

### Independent proof of separation

[The second Lean proof](ThreeGlobal/ScaleMinpoly.lean) avoids coefficient
automorphisms. Let $E$ now be any field containing $A$, let $y\in E$
be integral over $A$, and let $p$ be its minimal polynomial over $A$.
Inside $\Omega$, the chart field $H$ is also the fraction field of $A[T]$.
Indeed, the scaled coordinates belong to $A[T]$, and conversely $T$
and every $x_i=Y_i/T$ lie in $H$. The proof constructs both inclusions
with the prescribed coefficient embeddings.

The polynomial $p$ remains minimal over $H$. Since $A$ is normal,
$p$ generates a prime ideal of $A[Z]$. It stays prime when $T$ is
adjoined. Exchanging $T$ and $Z$ and applying Gauss's lemma gives
irreducibility over $H$. Now suppose $\gamma y=Ta$ with $a$ integral
over $R$. Scaling the roots of the monic minimal polynomial of $a$
over $R$ by $T$ gives the minimal polynomial of $\gamma y$ over $H$.
Its constant coefficient belongs to $T^r R$, where $r>0$ is its degree.
Thus the constant coefficient of $p$ belongs to $TR$ after substitution.
The same polynomial cancellation as above forces this coefficient to
be zero. Hence $y=0$.

These proofs share the scaled chart and the last polynomial cancellation.
The second proof needs neither a Galois hypothesis nor algebraicity of the
whole extension. It gives [`infinity_test_of_injective`](ThreeGlobal/ScaledInfinity.lean)
for any index type and any field with an injective, compatible map from
$K[x_i]$, in characteristic zero. To handle infinitely many coordinates,
[the chart proof](ThreeGlobal/ScaleChart.lean) uses unique factorization.
Localizing at a prime element leaves only one irreducible up to associates,
so this local ring is a DVR. The test is quantified over given extensions
of the partials. Such a family exists by applying
[`polynomial_partials`](ThreeGlobal/Coordinates.lean) with the fraction
field of $A$ embedded in $E$. The fixed-field theorem still uses finitely
many coordinates in the argument by mixed derivatives.

### 3.3. Stability at ramified primes

The [DVR theorem](ThreeGlobal/DvrStability.lean) is useful on its own.
Let $R$ be a DVR containing a field $K$ of characteristic zero, $t$ a
uniformizer, and $\Omega$ any extension of its fraction field $H$. A
$K$-derivation $D$ of $\Omega$ preserving $R$ and killing $t$ preserves
the integral closure of $R$ in $\Omega$. The Lean statement requires
a map $K\to R$ to ensure all positive integers are units. It does not
need that map to agree with the given $K$-algebra structure on $\Omega$.

For an integral element $z$, first restrict to $L=H(z)$. The quotient
rule gives $D(H)\subset H$. Differentiation of a minimal equation then
gives $D(L)\subset L$ by separability. This handles even a transcendental
ambient extension. The normalization $C$ of $R$ in $L$ is finite over $R$
and Dedekind by [finite separable normalization](https://stacks.math.columbia.edu/tag/09E8).
The Lean proof uses Mathlib's integral closure and ideal theorems here.

Consider the common denominator ideal
$$
J=\{a\in C\mid aD(C)\subset C\}.
$$
It is nonzero by clearing denominators on finitely many $R$-module
generators and using the Leibniz rule. Suppose $J\subseteq\mathfrak m$
for a maximal ideal of $C$. It lies above $(t)$. For each $a\in J$,
$\Delta=aD$ preserves $C$, kills $t$ and maps $R$ into $\mathfrak m$.

* **Preserving the prime.** For $x\in\mathfrak m$, some $s\notin\mathfrak m$
  and some $n\ge 0$ satisfy $sx^n\in(t)$, since $(t)$ has radical
  $\mathfrak m C_{\mathfrak m}$ after localization. If
  $\Delta x\notin\mathfrak m$, differentiating the relation for $n>0$
  gives
  $$
  x^{n-1}(x\Delta s+ns\Delta x)\in(t).
  $$
  The coefficient in parentheses stays outside $\mathfrak m$. Descent
  to $n=0$ is impossible. Thus $\Delta$ preserves $\mathfrak m$.
* **Killing the residue derivative.** For arbitrary $x\in C$, let $p$ be
  a monic integral equation over $R$. If $\Delta x\notin\mathfrak m$,
  differentiating $p(x)=0$ gives $p'(x)\in\mathfrak m$, since the
  coefficient derivatives vanish modulo $\mathfrak m$. Iterate using
  preservation of the prime. We get $(\deg p)!\in\mathfrak m$, impossible.
  Hence $aD(C)\subseteq\mathfrak m$ for every $a\in J$.
* **Cancelling the denominator.** Factor $J=\mathfrak m I$ with $I\ne0$.
  For $b\in I$ and $x\in C$, multiplication by $bD(x)$ sends
  $\mathfrak m$ into itself. Clearing a denominator and cancelling the
  nonzero ideal $\mathfrak m$ shows $bD(x)\in C$. Thus
  $I\subseteq J=\mathfrak m I$, contradicting ideal cancellation.

This proves $J=C$. Taking $t=T$ and $D=\delta_i$ proves
$\delta_i(O)\subseteq O$ at every prolongation at once. No bound on
ramification is required.

The checked identity $T^r\gamma(D_i y)=T\delta_i(T^r\gamma y)$ drops the
pole bound by one at each derivative. At bound zero the next derivative
lies in $TO$ after scaling. Affine integrality and separation force it to
vanish. The bound $m+1$ works for every ordered word.

## 4. Why the hypotheses matter

Affine integrality matters even before taking an extension. If $A=K[x]$,
then $y=1/x$ satisfies $\gamma y/T=1/Y\in R$ and $y\ne0$. This does
not contradict separation because $1/x$ is not integral over $A$.

A single prolongation cannot replace the full ring in the stated test.
Take $E=K(y)$ with $y$ transcendental and $F=K(x)$ with $x=y+y^{-1}$.
Inversion of $y$ is the nonidentity automorphism of this quadratic
extension. Then $y$ is a nonzero root of
$Z^2-xZ+1$ and integral over $K[x]$. Set $y=Tv$ with $v$ independent of
$T$. Now $Y=Tx=T^2v+v^{-1}$ has transcendental residue $v^{-1}$, so the
$T$-adic place in $K(v,T)$ lies over the prescribed base place. Here $y$
is divisible by $T$, while its conjugate $y^{-1}$ has a pole. This refutes
the single-place separation claim for arbitrary integral elements. It
does not refute the inertia theorem.

A DVR of characteristic zero can still have positive residue
characteristic. For $R=\mathbb Z[u]_{(p)}$ take $D=d/du$, which kills
$p$. An integral unit $v$ satisfying $v^p=u$ has derivative
$1/(pv^{p-1})$, which is nonintegral at a prime above $p$. This explains
why preservation at a ramified prime requires the unit hypothesis in the
argument above.

The fixed-field conclusion can fail over nonclosed constants. For example,
over $\mathbb Q(x)$, $\sqrt 2$ is fixed by every affine divisorial inertia
element. Its two conjugates remain distinct after reduction. The estimate
at infinity alone cannot rule out this constant extension.

## 5. A consequence for the actual branch locus

Let $d$ be the number of distinct geometric generic solutions. Under the
same Schubert hypotheses, the [divisor criterion](ThreeGlobal.lean)
`nonreduced_divisor_iff` gives
$$
d>1\quad\Longleftrightarrow\quad
\text{some geometric fiber above a height-one point of the flag chart is nonreduced}.
$$
For the forward direction suppose all these fibers were reduced. At a
given inertia element the [specialization map](ThreeGlobal/Every.lean)
is surjective, and its target has $d$ distinct planes by the
[count theorem](ThreeGlobal/Reduced.lean). It is therefore bijective,
forcing that inertia element to fix every plane. This contradicts
transitivity and finite agreement on pivot entries for two distinct
planes. The converse follows from the swap of two distinct sheets
at a nonreduced geometric fiber. The test is on the scheme pullback.
It allows an algebraically closed extension of the constant field to
describe the geometric point.

## Scope and checks

The fixed-field fact is classical. The [local inertia theorem](https://stacks.math.columbia.edu/tag/09EH)
and [purity of the branch locus](https://stacks.math.columbia.edu/tag/0BMB)
explain the alternative route in [the earlier review](ThreeInertiaReview.md).
The formal proof here uses derivations and finite agreement. We make
no claim of priority for derivative descent or the fixed-field theorem.

The [consumer checks](checks/ThreeGlobalGuide.lean) expand the rank
inequalities, the generic flag entries and the maps on both objects. One
automorphism induces the corresponding permutations via the natural
bijection. The claim does not prescribe two independent permutations.
An internal referee also checked stability by the following different
argument. In a localization of $C$ at a maximal ideal, write $t=u\pi^e$
with $u$ a unit. Choose the least $c\ge0$ for which
$\Delta=\pi^cD$ preserves this local DVR. A bound comes from clearing
denominators on module generators and differentiating fractions with
unit denominator. Then $e u\Delta\pi=-\pi\Delta u$. Thus $\Delta$ preserves
the maximal ideal. For $c>0$ the induced residue derivation kills the base
residue field and hence its finite separable extension. This contradicts
minimality of $c$. This local argument is a mathematical cross-check.
The denominator-ideal argument is the one formalized in Lean.

See the [printed statements](three-global-evidence/statements.txt) and
[replay log](three-global-evidence/verification.txt). The theorem concerns
the generic full-flag family. It neither identifies this action with
analytic continuation nor proves the general-partition statement for
higher $k$ or for one-input pencils.
