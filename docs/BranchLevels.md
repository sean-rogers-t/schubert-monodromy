# Ramification of an arbitrary ordinary Schubert problem along a flag pencil

Write $n=k+m$ for $\operatorname{Gr}(k,n)$ and $\mathbb{k}$ for the constant field. Take positive degree $d$ with independent flags in characteristic zero over algebraically closed constants. Let $B$ be the product of the complete flag varieties. In one flag $F^i$, move just its $p$-space between the fixed $(p-1)$- and $(p+1)$-spaces. All fixed data are general. Write $L$ for the resulting projective line, $C$ for the complete solution curve over it and $R$ for its total ramification degree. Count branch points on the **parameter** line.

**Main conclusion.** For every such problem of degree greater than one there is a single flag step whose general pencil realizes the entire group. At least three different flags each have such a step. Some other steps give disconnected curves, even for a problem with group $S_2$.

There are two different calculations.

* The weighted count $R$ in §1 uses only classical Schubert geometry and adjunction. It includes disconnected curves and simultaneous double points. There is a second intersection formula in §4.
* Given the written full classification, §§2–5 compute the separate reduced branch classes, distinct branch values, geometric monodromy on the line, component count and common genus. Section 3 gives an additional rationality argument. Section 6 explains more general pencils and the difference between moving one step and moving one flag.

These are **written proofs**. The Lean results for special problems in this repository do not formally certify these extensions. The numerical implementation is [flag_pencil.py](../checks/flag_pencil.py).

## 1. A curve in the Grassmannian and the weighted formula

A flag step can be ignored unless it is a positive corner
$$
       p=m+r-\lambda^i_r,\qquad \lambda^i_r>\lambda^i_{r+1}
$$
using one-based rows and an extra zero. Indeed the later pivot in a run of equal parts forces all earlier ones by dimension, also scheme-theoretically by expansion of minors. Zero parts impose no conditions. At an unused step the curve is $d$ disjoint copies of the line and $R=0$.

At a positive corner lower that part by one, obtaining the list $\mu$. The $r$-th pivot of that input has moved to $p+1$. Impose this lowered list in the Grassmannian using the fixed steps. Its total codimension is $km-1$.

**Why this really is the pencil curve.** General translates meet the Schubert cells transversely in characteristic zero. No cell of extra codimension two or more occurs, and a codimension-one change consists of moving a single pivot back one step. Consequently at every specified lowered pivot the required rank is exact. At the moving input the dimensions at $p-1,p+1$ are $r-1,r$. Getting $r$ at $p-1$ would cost two boxes, and moving the next pivot to $p+1$ would force the $r$-th back as well. These statements use a general completion of the fixed flags, which leaves the imposed conditions unchanged.

On a Schubert locus with exact pivot dimensions its flag resolution is an isomorphism, since the intermediate subspaces are the kernels of constant-rank maps. Over rings this follows on an invertible minor chart by row reduction and the vanishing of larger minors. The locus is smooth because the resolution is a projective bundle tower. Thus the lowered intersection is smooth by transversality, with no issue at an extra cell of codimension one. The line in $F^i_{p+1}/F^i_{p-1}$ induced by the $r$-space gives the **unique** intermediate step satisfying the original condition. The same kernel calculation constructs it in families. The pencil incidence is the graph of this morphism.

For finiteness one can use the universal resolved incidence. It is proper irreducible, generically finite of degree $d$ over $B$. For example over a single central solution the nested marks can first be chosen inside it and the flags containing them chosen from largest to smallest. This gives the incidence by towers of Grassmannians. The locus of positive dimensional fibers has codimension at least two in $B$ by the dimension formula, since its inverse image is proper closed. A general fiber of the projection forgetting the step avoids it. Thus $C\to L$ is finite of degree $d$ with no contracted components.

For each $t,j$ write $d_{tj}$ for the top Schubert product of the lowered list with a box added to row $j$ of input $t$, zero for an illegal addition. In particular $d_{ir}=d$. By Pieri $A=\sum_j d_{tj}$ is independent of $t$ and is the Plücker degree of $C$. Then
$$
 \boxed{\displaystyle R=2d-n A+
      \sum_{t,j}(\mu^t_j+j-1)d_{tj}.}
$$

Indeed for one flag write $E_j\subset F_{m+j-\mu_j}$ for the nested $j$-spaces of the resolution. Put $x_j=c_1((E_j/E_{j-1})^\vee)$. The $j$-th stage chooses a line in a bundle of rank $m+1-\mu_j$ with first Chern class $\sum_{\ell<j}x_\ell$. Its relative canonical class is $-(m+1-\mu_j)x_j-\sum_{\ell<j}x_\ell$. The canonical class of the full tower is therefore
$$
               -\sum_j (n+1-j-\mu_j)x_j .
$$
On the curve $\deg x_j$ equals the corresponding $d_{tj}$. The last coordinate at the pivot gives a section of the dual line. For a legal addition its zero divisor imposes the earlier pivot with multiplicity one, by the same projective bundle construction and transversality for the top problem. If illegal, the zero is impossible on the curve. A pivot already at its minimum cannot move, and moving onto a preceding pivot would require two boxes. Also $\sum_j x_j$ restricts to the Plücker class. For the transverse intersection of $s$ inputs add the canonical classes and subtract $(s-1)K_{\mathrm{Gr}}$, with $K_{\mathrm{Gr}}=-n$ times the Plücker class. This gives $\deg K_C=R-2d$ by Riemann–Hurwitz summed over components.

## 2. One reduced branch divisor for each level

This section uses [Recursive §§3–4](Recursive.md) for local inertia and the strict cross comparison, and [Full §§4,6–7](Full.md) for the tangent ranks and full group. The application to divisors and pencils is a further deduction. The input to the calculator is described in [Algorithm](Algorithm.md).

A branch component means a *prime divisor of B* ramifying in the generic solution field, equivalently in its Galois closure. Equivalently one takes the reduced closure of the branch on the finite open of the marked incidence. This convention excludes extraneous factors of a displayed resultant or the discriminant of a nonintegral choice of primitive generator.

Order the levels of the full wreath action from the root downwards, the reverse of the calculator's list. Put

$$
 M_a=\binom{N_a}{j_a},\qquad c_a=\binom{N_a-2}{j_a-1},
 \qquad u_a=c_a\prod_{\ell>a}M_\ell .
$$

There is exactly one branch component $D_a$ for each level. At a general point of $D_a$ there are $u_a$ distinct ordinary double solutions and $d-2u_a$ other solutions. Inertia is conjugate to the pure transposition of two letters at a single parent of level $a$. Each $D_a$ and its ramified prime on the marked solution incidence are rational. The latter maps to $D_a$ with degree $u_a$. The trace discriminant of the normalized solution cover in codimension one has cycle $\sum_a u_a D_a$. Each reduced class $[D_a]$ is twice an integral Picard class. In degree one the list and branch are empty.

For each arm use just the marks at positive strict corners $p=m+j-\lambda_j$ with $\lambda_j>\lambda_{j+1}$, allowing the last row by adjoining zero. The ambient vector dimensions along each arm increase strictly to the center, and the prescribed dimensions also increase strictly between consecutive proper marks. At the center equality of prescribed dimensions with the last mark is allowed. The Euler calculation is unchanged by telescoping. On the open of injective arrows the frames form a locally trivial product of general linear groups over the partial flag product. The missing steps of the full flags give a product of flag bundles. Thus both changes of base are smooth and locally products with irreducible rational fibers. Branch primes pull back one-to-one, and their inertia actions are unchanged. For example on a product chart normalization commutes with the smooth pullback and, at the generic point of a pulled-back divisor, a uniformizer remains a uniformizer with transcendental residue enlargement. The noninjective locus of an arrow from dimension $p$ to dimension $r>p$ has codimension $r-p+1\ge2$, so every affine branch prime meets that open. The flag argument on its own avoids assumptions about noninjective square arrows.

The marked incidence over flags is smooth irreducible and proper by the frame chart and the independent-arrow incidence. It is finite away from codimension at least two by the dimension argument of Recursive §3. Wherever finite, every proper corner mark is the exact intersection of that step with the central plane. If a mark had excess, at the first such mark there would be a positive-dimensional choice of intermediate subspace containing the preceding one. Any such choice extends to all the later marks by their dimension inequalities. On the exact open, the marks are kernels of constant-rank matrices. Pivoting an invertible minor and imposing the larger minors recovers those kernels on test rings, so the marked and ordinary determinantal solution schemes coincide there. This identifies the local multiplicities with those for actual central planes.

### The count and the sign characters

There is a short verification independent of sign transport across dimensions. In the full wreath action the orbital of distinct leaves is specified by the first level of difference and the exchange size there. This follows by independent transitivity on descendants of distinct children. By Recursive §§3–4, all swaps of one nontrivial divisorial inertia involution are in a single orbital, and two different swaps have strictly unequal cross distances. Thus all moved leaves first change at one level. At that level there can be only one parent with nontrivial letter action. Otherwise moving a leaf at one parent would leave its distance to a leaf at the other parent unchanged, by the orbital description. Leaves whose children are fixed there are fixed altogether.

The letter action at the moved parent is a single transposition. The proof in Full §6.4 works at arbitrary levels using that orbital description. For $j=1$, two letter swaps have equal cross distances. For $j\ge2$, suppose there are $t\ge2$ disjoint transpositions and $f$ fixed letters. If $f>0$, moved subsets of exchange sizes 1 and 2 exist. After picking one letter from each of the selected pairs, every remaining size from 0 to $2(t-r)+f$ can be filled by fixed letters and whole pairs for $r=1,2$. For $f=0$, use sizes 1 and 3 for odd $j\ge3$, and 2 and 4 for even $j\ge4$. The bound $j\le N/2$ ensures feasibility. These distinct exchange sizes contradict the single orbital. For $f=0,j=2$ the four subsets picking one from each of two transposed pairs give two different swaps with equal cross distances. In each argument arbitrary descendant lifts work.

The involution can have descendant transports at its exchanged children. They are mutually inverse at each such pair, and conjugating independently below the children kills them. This gives the pure transposition claimed above and the cycle count $u_a$. There is a character $\chi_a$ multiplying the local *letter* signs at all parents of level $a$. It is nontrivial and is negative on an inertia generator precisely at first movement of level $a$. Thus every level occurs by the affine branch principle applied to the quadratic field of $\chi_a$. Using signs of permutations of leaves instead would lose even values of $u_a$.

Every swapped pair at that level has the same displacement vector $b$, by the orbital description. To see uniqueness of its prime on affine arrows, form the global incidence with a subobject $H$ and a projectivized morphism $H\to V/H$ of vertex ranks $b$. Over vertex Grassmannians and the choices of projective rank matrices, its free diagonal and extension blocks are a vector bundle in adapted bases. It is irreducible of dimension
$$
 \dim\mathcal A +2\langle h,q\rangle
 -\langle h-b,q-b\rangle -1=\dim\mathcal A-1 .
$$
Here the second pairing vanishes by Primitive §2 for the realized displacement. The projective rank count is that of Full §2.2 with one scalar removed. Every branch prime of this displacement is contained in the closure of the image by the tangent rank equality in Full §4.1. This last input is essential since in general a first derivative could lose rank. An irreducible closed set of at most divisorial dimension cannot contain two different divisors. This also recovers the unique ramified prime on the marked incidence, using the same argument before projecting to arrows. The frame argument above transfers these assertions to flags.

In the field for $\chi_a$, write a square root of a rational function on $B$. The odd valuations of that function are precisely $D_a$. Its principal divisor gives $2\mid[D_a]$ in $\operatorname{Pic}(B)$. The local discriminant exponent for the solution cover is $u_a$ since each quadratic pair over a strict trait contributes one.

## 3. Rationality, including more than one simultaneous swap

The division by changes of bases matters. Rationality after adjoining frames alone would give only stable rationality. I work on partial flags with the above proper corners. Adding back omitted flags is a rational bundle.

Fix a branch prime $D$ and let $R$ be the irreducible reduced ramified prime above it. First, $R$ is rational. A generic point of $R$ has a unique projective tangent $[f]$ in $\operatorname{Hom}(H,V/H)$, with rank $b_0$ at the center. At a marked step $V_s$, put $U_s=H\cap V_s$ and $W_s=(H+V_s)/H$. The tangent condition and ranks are
$$
 f(U_s)\subset W_s,\qquad \operatorname{rank} f|_{U_s}=b_s .
$$
Indeed the marked tangent maps are the restrictions of $f$, because the exact intersection ranks identify the quotient arrows with inclusions. Choose $H,[f]$ first. These are rational parameters by the Grassmannian and fixed-rank charts. On each arm choose the flag of $U_s$ with those fixed intersections with $\ker f$, a rational stratum. Explicitly choose its flags of intersections and images in the quotient, then compatible graph lifts, a linear space after splitting. Choose the $W_s$'s downwards from the center, containing $f(U_s)$ at each step. These are Grassmannian choices. Lift the flags to $V_s$'s by compatible maps $W_s\to H/U_s$, again a linear space. One may split all bundles on dense open charts. The resulting irreducible rational incidence contains the generic ramification data. Its image is critical, so the image closure on the marked incidence is exactly $R$. At the general point the tangent is unique. This proves rationality of $R$.

For $D$ there is a further step. The generic map $R\to D$ can have degree greater than one. We compare two towers over *the same* conormal data. For a conormal $[N]$ on the injective arrows, view an arrow $s\to t$ as inclusion $V_s\subset V_t$, and $N_{st}:V_t\to V_s$ as a reverse map. These maps are intrinsic on the partial flags once all arm spaces are the actual subspaces of $V=V_0$. Indeed the arrow frame bundle is locally a product, and its conormal is the pullback of the conormal on the flag base. Changing the frames transforms the reverse maps by the induced changes of bases, up to common scale.

Use the generated $E$ and saturated $F$ from Recursive §4. At the center $E_0$ is the sum of the incoming images, and $F_0$ is the intersection of their kernels. Along a proper step $s\to t$ one has
$$
 E_s=\operatorname{im}N_{st},\qquad F_s=V_s\cap F_t=V_s\cap F_0.
$$
Indeed the moment equation at $s$ identifies $N_{st}|_{V_s}$ with the incoming reverse map followed by inclusion, or with zero at a leaf. Thus the preceding images lie in $E_s$. Also if $v\in V_s\cap F_t$, then $N_{st}(v)=0$, whence the incoming reverse map kills $v$ by injectivity of inclusion. This proves the backward recursion for $F$. The raw common kernels before saturation need not form a subrepresentation.

Write $Z_s=V_s/F_s\subset Z_0=V/F_0$. Each reverse map factors as
$$
 V_t\longrightarrow Z_t\xrightarrow{\nu_{st}}E_s\longrightarrow V_s.
$$
Retain only the following rational data of a general branch flag.

* The pair $E_0\subset F_0\subset V$.
* The flags of $E_s$ in $E_0$ and of $Z_s$ in $Z_0$, allowing equalities.
* The tuple of $\nu_{st}$ up to common scalar.

Let $C$ be the irreducible closure of these data. No rationality assumption on $C$ is needed. Work on a dense open where all dimensions are fixed, and set $e_v=\dim E_v$, $w_v=\dim F_v$, $z_v=\dim Z_v$, $y_v=h_v-e_v$, $l_v=w_v-h_v$. All moment equations involve only the retained data. At a proper vertex they are restrictions of the outgoing $\nu$ to $Z_s$ identified with the incoming $\nu$ followed by inclusion of its image, and at the center they express a zero sum in $\operatorname{Hom}(Z_0,E_0)$.

Over $C$ construct a tower $J$. Descend each arm from the center.

1. Choose $F_s\subset F_t$ of dimension $w_s$ containing $E_s$.
2. Choose $V_s\subset V_t$ with intersection $F_s$ with $F_t$ and with image $Z_s\subset Z_t$. This is an affine space of dimension $z_s(w_t-w_s)$ after splitting.

Construct a second tower $I$ with $H$ marked. At the center choose $E_0\subset H_0\subset F_0$ of dimension $h_0$. At each step first choose $H_s\subset H_t$ of dimension $h_s$ containing $E_s$, then $F_s\subset F_t$ containing $H_s$, then $V_s$ as in step 2. All ranks are feasible since the data occur over general $D$. Both towers are irreducible and rational over $C$, built from Grassmannian and affine bundles. Their difference in dimension is
$$
 \begin{aligned}
 \dim I-\dim J
 &=y_0 l_0+\sum_{s\to t}
 \big(y_s(h_t-h_s)+ l_s(w_t-w_s)
       -(w_s-e_s)(w_t-w_s)\big)\\
 &=y_0l_0+\sum_{s\to t}y_s(l_s-l_t)
 =\langle y,l\rangle=0.
 \end{aligned}
$$
The last equality is exactly balance of the finite positive generic residual problem on $F/E$ from Recursive §4.

Every point of $I$ reconstructs a nonzero tuple $[N]$ by the displayed factorization, satisfying the critical equations. In particular $N_{st}$ kills $H_t$ and lands in $H_s$, and the moment equations persist. Its image on the marked incidence is contained in the critical locus and contains the generic point of $R$. As that locus is proper and $I$ irreducible, the image closure equals $R$. The generic $[N]$ there is unique, so the retained data, all $F_s$'s and all $H_s$'s can be read back. Hence $I$ is birational to $R$.

Forgetting $H$ sends $I$ into $J$. Its image dominates $D$ in the flag space, so has dimension at least $\dim D=\dim I=\dim J$. Thus $I\to J$ is dominant, and $J$ maps birationally to $D$ by uniqueness of the generic conormal and the retained data. The towers $I,J$ are birational over $C$ since their generic fibers are rational of the same dimension. Therefore $D$ is rational. This birational equivalence need not be the finite forgetful map of degree $u_a$.

**A shorter proof of the dimension equality.** One can omit the displayed calculation and the appeal to the residual genericity theorem. Every point of $J$ reconstructs a candidate $[N]$. By the moment equations it annihilates the frame directions, hence defines a nonzero covector on the flag base. It annihilates the differential of $J\to B$ as well. Locally take frames keeping all $E_v$'s fixed, including a moving frame at the center. This last adjustment changes the arrow variation by an infinitesimal central base change, also annihilated by the moment equation. In these frames each variation $\dot M_{st}$ sends $E_s$ into $E_t\subset F_t$. Thus $N_{st}\dot M_{st}$ lands in $E_s$ and kills it, giving zero trace. Generic smoothness in characteristic zero precludes dominance of $J\to B$. Its image closure contains $D$, so equals $D$. At a general point the reconstructed covector necessarily spans the conormal by generic separability onto $D$. This recovers every retained datum and $F_s=V_s\cap F_0$, proving $J$ birational to $D$ directly. Hence $\dim J=\dim D=\dim R=\dim I$, which suffices to compare the two rational towers over $C$.


## 4. Prefix covers and adjunction

For the first $a$ levels let $d_a=\prod_{\ell\le a}M_\ell$, with $d_0=1$. A prefix cover of degree $d_a$ can be taken to be an actual balanced subobject problem on the same independent arrows. The complete nearest step of Full gives the next coarser quotient directly. At a noncomplete nearest step, take the adjacent intersection or sum problem. This replaces the innermost $j$-subsets by $(j-1)$-subsets on the same letters and retains all coarser prefixes, by Full §7. Repeat until the bottom level is complete and collapse it. The auxiliary adjacent covers are not themselves the desired coarser prefixes. If using normalization in Algorithm §2, its positive corner ranks occur among the old marks. Indeed a strict positive drop of its suffix maximum occurs at a jump $\ell$ with $w+\ell-p>0$, giving the same flag dimension $p$. One can also keep the original ambient star, since the new subobject dimensions need no monotonicity hypothesis in the classification and the original arrows are still injective generically.

Project $B$ to $B'$ by forgetting one step $F^i_p$. Take a general fiber $L\simeq\mathbb P^1$. Every prefix incidence is smooth and proper over the constants. Its map to $B'$ is dominant and has smooth pure one-dimensional fibers over an open by generic smoothness and properness. Each nonfinite locus in $B$ has codimension at least two, hence misses $L$. Similarly the general $L$ avoids all intersections between distinct branch divisors, their singularities and any prescribed codimension-two exceptional sets. A branch divisor meeting $L$ dominates $B'$ and is generically finite separable there, giving transverse intersections. Thus every restricted cover is finite with smooth projective source, potentially disconnected. These conclusions hold over a common open for the finitely many prefixes.

Use the ambient Grassmann bundle $A=\prod_{v,L}\operatorname{Gr}(h_v,W_v)$, the fiber product over $L$ including the center. The $W_v$'s are trivial except for a retained moving step, where $W_p=\mathcal O^{p-1}\oplus\mathcal O(-1)$, by a splitting of the bounding spaces. If this step is omitted all bundles are constant. Write $S_v,Q_v$ for the subspace and quotient bundles. The incidence is the zero scheme of the arrow section of
$$
 \mathcal E=\bigoplus_{s\to t} S_s^\vee\otimes Q_t .
$$
It has the expected codimension since the Euler pairing is zero and the source has dimension one. Hence the section is regular, even though the individual arrow maps of this family are inclusions and are not general global sections. Put
$$
 R_a=\int_A c_{\rm top}(\mathcal E)
              \big(c_1(\mathcal E)-c_1(T_{A/L})\big),\qquad
 T_{A/L}=\bigoplus_v S_v^\vee\otimes Q_v,\qquad R_0=0 .
$$
Adjunction identifies this with total ramification degree on the smooth source. Restriction to the prefix action gives
$$
 R_a=\sum_{\ell\le a} (D_\ell\cdot L)c_\ell
                 \prod_{\ell<r\le a}M_r,\qquad
 b_{a,i,p}=D_a\cdot L=\frac{R_a-M_aR_{a-1}}{c_a}.
$$
Thus $b_{a,i,p}$ counts distinct values of this branch type on the line. It is nonnegative by construction and even by §2. The number of distinct branch values is the sum of these unweighted counts. The classes of the $D_a$'s are determined by the resulting arrays of degrees on the simple flag lines. The Plücker class at each step has degree one on its own simple line and zero on the others. A prime of degree zero on a given simple line is vertical for that projection. Its being independent of a whole flag variable is equivalent to vanishing at every step of that flag.

## 5. The precise pencil group, components and genus

In this section $C$ counts the geometric components of the curve. Call level $a$ active when $b_{a,i,p}>0$. On the generic fiber over $K=\mathbb{k}(B')$, the total function field is $K(t)$, so the arithmetic group is the original group $G$. The geometric group $N$, after extending $K$ to an algebraic closure, is normal in $G$. Over that algebraic closure the group is generated by the inertia subgroups on $\mathbb P^1$. Quotient by their normal closure would be everywhere unramified, hence trivial by Riemann–Hurwitz. Each such inertia is a conjugate of the original one at a transverse intersection, and every active type occurs. Normality in $G$ now gives exactly the normal closure **in $G$** of the pure transpositions for active levels.

The same statement holds for general closed choices after shrinking the base. One algebraic justification uses the normalization of $B$ in the full splitting field. It is finite, normal and proper. Its singular locus has codimension at least two, so a general line misses its image. The restricted Galois curves form a smooth proper family over a dense open of $B'$ by generic smoothness. After shrinking, the geometric connected components form a finite étale scheme over this open, by Stein factorization for a smooth proper family. The group $G$ acts on this finite set in families. Its permutation representation on that set is locally constant up to isomorphism. The group of a connected component over the transverse part of a line is its stabilizer in the $G$-torsor, exactly the geometric line group up to conjugacy. Removing the finite branch fibers from a smooth connected curve leaves it connected. This proves the claimed passage to general specializations, and the same reasoning applies to the source of every prefix cover.

For a more explicit description, let $r$ be the first active level. There are $C=\prod_{\ell<r}M_\ell$ prefixes preceding it. In each of these disjoint subtrees, $N$ is the full remaining wreath group subject precisely to the vanishing of the product of letter signs at each *inactive* level within this subtree. The subtrees are independent. Indeed the pure transpositions in the normal closure act separately in every such subtree. The top symmetric group of a subtree is killed in the quotient by its normal closure. The $M_r\ge2$ copies of the remaining lower group then have equal images by transitivity, and commute since the copies originally commute. Thus the quotient is abelian. The abelianization of a full iterated wreath group is one sign per level by the same argument and the independent sign characters. Killing the active generators leaves exactly the inactive signs. In particular one should distinguish transitivity from obtaining the whole wreath group. The latter is equivalent to activity at every level.

The action inside a subtree is transitive. Between adjacent child subsets at level $r$ one can prescribe arbitrary descendants at both ends of the swap, by conjugating with independent descendant permutations. The connected Johnson graph and a detour through a neighbor connect any two choices, even under the same child. Thus the restricted source has $C$ connected components. When no level is active use $C=d$, giving $d$ copies of the line. All components have the same genus since arithmetic conjugation permutes them transitively at the geometric generic line, and these genera persist over a dense open of the base. Riemann–Hurwitz summed over components gives
$$
 g=1+\frac{R_{\rm full}/2-d}{C}.
$$

### 5.1. Nesting of branch supports

**Theorem.** The active levels of any step form a suffix of the outer-to-inner list. Equivalently, for the sets of all flag steps of positive degree in the reduced branch classes,
$$
           \operatorname{supp}(D_1)\ \subseteq\
           \operatorname{supp}(D_2)\ \subseteq\ \cdots\
           \subseteq\operatorname{supp}(D_t).
$$
This removes all the possible extra sign constraints in the preceding group calculation. The line acts by the **independent full remaining wreath groups** on the components. In particular its action is the full original group exactly when its solution curve is connected.

Here is the key argument. Let $X$ be the smooth marked incidence of §2 with its proper map $X\to B$, $E=\mathbb{k}(X)$, $K=\mathbb{k}(B')$, so $\mathbb{k}(B)=K(z)$ for the projection forgetting the step. Use the ordinary positive corner star and the **entire** proper incidence, including the locus where a mark could have choices. Fix an inactive level $a$. Its divisor $D_a$ is vertical, as is the unique ramified prime $R_a^*$ over it. We claim that there is a rational function on $X$ with just **one simple pole divisor**, namely $R_a^*$.

Indeed take the reduced mixed polynomial $J_b(H,Z)$ of [Full §§2.2, 4.2](Full.md) for the displacement of this inertia. Here $H$ and $Z$ mean the arrow tuples on the marked subobject and quotient, respectively. Choose a minimal tensor expression
$$
                J_b(H,Z)=\sum_{\ell=1}^v P_\ell(H)Q_\ell(Z).
$$
Both lists are linearly independent. Separate semi-invariance of $J_b$ forces every $P_i$ to have the same first character and every $Q_j$ the same second character, by independence in the other list. Thus **all** the fractions $P_iQ_j/J_b$ are rational functions on $X$. On changes of subobject and quotient frames the characters cancel. Changes of splittings have no effect on the diagonal arrows.

The denominator cuts out precisely the reduced prime $R_a^*$ in these local frames. To check this, pull up to the bundle of ambient arrow frames over the corner flags and use the single-incidence chart. The diagonal and extension arrows are free except for the open injectivity requirement. The irreducible hypersurface $J_b=0$ there is exactly the closure of the ramification stratum by [Full §4.2](Full.md), with the frame and extension choices unconstrained. Equivalently its preimage before imposing injectivity is locally a product over the vertex Grassmannians with the reduced hypersurface and an affine space. It is irreducible globally since these are local products over an irreducible base with nonempty overlaps. The injective open meets it. Smooth locally trivial descent and adjoining the unused flags preserve the prime and its multiplicity. This argument also covers the exceptional locus of the marked incidence. Merely checking divisors on the finite open of $B$ would leave possible extra poles on $X$.

On that prime the two diagonal tuples are individually general by [Full §4.2](Full.md). Hence we can take $P_iQ_j$ nonzero at its generic point. The resulting fraction $f$ has order $-1$ there and is regular off it. In particular $f$ is regular on the **proper integral generic fiber** over $K$, so $f$ is algebraic over $K$. One can see this by mapping the proper fiber to the affine line. Its image is an integral closed point.

Prolong the valuation at $R_a^*$ to the splitting field. The ramification index over $B$ is two both for $E$ at this prime and for the splitting field at the prolongation. Thus the normalized value of $f$ upstairs is still $-1$. Inertia cannot fix $f$, since the values of elements of the inertia fixed field are even in this normalization. But the geometric line group fixes $f$ because it fixes the algebraic constants over $K$ in the splitting field. In the action on field embeddings of $E$ this means the chosen sheet and its inertia mate belong to **different** geometric line orbits. If a strictly earlier level were active, both sheets would have the same prefix before the first active level, contradicting transitivity on its descendants proved above. This proves nesting.

**A second check by intersection on a surface.** The products in the numerator are sections of the same line bundle as $J_b$, namely $\mathcal O_X(R_a^*)$, and some section is nonzero at its generic point. Localize the projection to $B'$ at the generic point of the divisor under $D_a$. This is a regular proper surface over a DVR, flat by torsion freeness. The curve $R_a^*$ in the special fiber has self-intersection at least zero by restricting the indicated section. The principal special fiber has multiplicity two there. Its intersection with $R_a^*$ is zero, so positivity of local intersections forces disjointness from every other component. The part $2R_a^*$ is therefore open and closed in the special fiber. Over the completed DVR it lifts to an open and closed part of the surface, by lifting idempotents through the thickenings and proper formal functions. The degree of the line bundle from the moving flag step is constant on this flat part, by constancy of Euler characteristics for the bundle and for the structure sheaf. The special degree is $2u_a$ since the map to the special line has reduced degree $u_a$. A nonempty general component has degree $d/C$. If there were an earlier active level, $d/C\ge 2 M_a\prod_{\ell>a}M_\ell>2u_a$, since $2c_a\le M_a$. This gives the same contradiction independently of the pole valuation argument.

For a third proof giving a quantitative inequality on the branch classes, and a primitive element with controlled poles, see [Poles](Poles.md).

### 5.2. Consequences

If $d>1$ the outermost reduced branch divisor has positive degree in some step, since effective nonzero divisors on the projective flag product have nonzero class and the step lines are dual to the Plücker generators. **Moving that one step gives the entire group.** In fact at least three distinct flags each supply such a step, by the argument of §6. For $d=1$ the group is trivial for every available pencil.

This also gives a count of components and their common genus for **every nonempty general ordinary Schubert curve** of total codimension $km-1$. Insert an additional empty shape and raise it to a single box. The resulting degree is its positive Plücker degree. Apply §1 to the new box and §5 to the resulting pencil. Any other positive addable box would give the same component count and genus, by the graph isomorphism. Compare [the independent Euler-characteristic calculation](CurveEuler.md).

For a newly added single box there is a [short independent proof](OneBox.md) of simple branching, the exact product of symmetric groups on the individual components, and the resulting extension of the group on components. It uses no part of the full wreath classification.

## 6. Moving one flag, rank-one pencils and a counterexample to universal support

There is a robust one-parameter extension. Take fixed morphisms $c_i:\mathbb P^1\to\mathrm{Fl}(V)$, allowing constants, and translate them independently by general $g_i\in\mathrm{GL}(V)$. If the step degrees in the Plücker embeddings are $d_{ip}$, then the number of distinct values of type $a$ on this parametrized line is
$$
 \sum_{i,p}d_{ip} b_{a,i,p}.
$$
The same group and genus rules hold with these counts. In particular the active levels are a suffix, since a union of suffixes is a suffix. Indeed the universal evaluation from $\prod_i\mathrm{GL}(V)\times\mathbb P^1$ to $B$ is smooth with geometrically integral generic fiber. Over the parameter $t$ and a tuple of target flags, choosing the translating matrices is a product of Borel torsors with rational sections on dense charts by adapted frames. In particular the total function-field change preserves $G$. Smoothness gives the codimension bounds and generic separability gives transversality as above. Apply the same normal-subgroup and family arguments, using properness over the translating parameter space.

A particularly simple template is $F^i_\bullet(t)=(1+t\,v_i\ell_i)F^i_\bullet$ with $\ell_i(v_i)=0$, $\ell_i$ nonzero on the first line and $v_i$ outside the penultimate hyperplane. Every proper step traces a projective line with Plücker degree one. In an adapted basis only one vector moves, and the limit is $(F^i_p\cap\ker\ell_i)+\langle v_i\rangle$. These are nested, giving the whole morphism including infinity. Independent translations conjugate these rank-one nilpotents, preserving the description. For one moving flag this gives all the levels using any step of that flag, matching the subgroup for the whole moving flag by the same horizontal-divisor argument on the big affine cell of that flag. For several moving flags the supports are united. Moving all flags except at most two by *independent* such pencils with one common parameter gives the whole group. Indeed each $D_a$ uses at least three flags by Wreath §2, also immediately from evenness here. On two full flags a diagonal-invariant prime must be a complementary-step incidence of class $(1,1)$ at those steps, since opposite flags form the open orbit. A prime supported on just one flag is impossible by transitivity. In particular with at most three nontrivial flags, moving any one of them by a general rank-one pencil suffices. Using a single common change of coordinates on all flags would instead be a trivial family.

A positive corner need not be active, even when there is only one level. On $\operatorname{Gr}(3,7)$ take $(3,2),(1,1)^3,(1)$. Write $S^2\subset A^4$ for the first input and $K_i^5$ for the next three. For a solution $H$, the plane $L=H\cap A$ meets $S$ and the three $K_i\cap A$ in $A$, giving the two ordinary solutions of the four-lines problem in dimension four. Here $H\subset A$ would require it to contain all three $K_i\cap A$, impossible for general choices. For each $L$, the line $H/L\subset V/L$ must lie in the three hyperplanes $(K_i+L)/L$. They leave a two-space. To see independence, fix the $K_i\cap A$ first. The three induced forms on $A/L$ are nonzero, and their extensions by arbitrary forms on $V/A$ vary independently as the $K_i$'s vary. Thus the three forms are independent for both $L$'s simultaneously. The final box requires $H$ to meet a general four-space $T$, giving the unique remaining line in the additional hyperplane $(T+L)/L$. The upper choice has degree two and is independent of $T$. The final flag therefore sees no branch and has trivial geometric monodromy, even on its entire transverse parameter space. This is also verified by the adjunction calculation below.

## 7. Independent arithmetic tests

I evaluated the integrals by rational arithmetic using the Grassmannian pushforward formula in formal Chern roots. At vertex $v$ of ambient rank $n_v$, take roots $0,1,\ldots,n_v-1$. For a choice of $h_v$ roots $S_v$, let the remaining set be $T_v$. For two such sets write
$$
 P(S,T)=\prod_{s\in S,t\in T}(t-s),\qquad
 L(S,T)=\sum_{s\in S,t\in T}(t-s).
$$
Sum over all states the weight
$$
 \frac{\prod_{s\to t}P(S_s,T_t)}
      {\prod_v P(S_v,T_v)}
 \left(\sum_{s\to t} L(S_s,T_t)-\sum_v L(S_v,T_v)\right).
$$
The pushforward is of degree one in the roots, symmetric separately at each vertex. Subtract the same sum with the last root of the moving vertex *increased* by one from the original sum. This recovers $R$ because $\deg W_p=-1$. The unshifted sum itself need not vanish. Omitting the parenthesized factor gives the ordinary degree as a check. The star permits summing each arm separately conditional on its target subset, propagating both the total weight and its linear moment. I used the existing group calculator to find the successive prefix problems, skipping intermediate adjacent subset-size replacements.

The following numerical results use the original flag order and root-to-leaf order of levels.

* Four boxes on $\operatorname{Gr}(2,4)$ give $R=2$ for each. On $\operatorname{Gr}(3,5)$ the list $(2),(1)^4$ gives $4,2,2,2,2$.
* The $\operatorname{Gr}(3,7)$ example has $R=2$ at each of the first five proper positive corners and zero at the final box.
* Four $(2,2)$'s on $\operatorname{Gr}(4,8)$ have $R=12$ at any of their four input steps. The one subset level $(4,2)$ has $c=2$, giving six distinct branch values and genus one.
* On $\operatorname{Gr}(4,9)$, the list $(4,2),(4,1),(2,1,1),(2,1,1),(1)$ has levels $(2,1),(3,1)$. In its first flag, moving step 2 gives $R_1=2,R_2=38$, hence two outer and 32 inner branch values, one component of genus 14. Moving step 5 gives $R_1=0,R_2=12$, hence just 12 inner values, two components of genus one.
* Across the 154 problems in the validation file linked in [Algorithm §5](Algorithm.md) for $\operatorname{Gr}(4,9)$, all 1,285 positive corner choices passed the nonnegativity, evenness, degree and integral nonnegative genus checks. Exactly 645 choices met both levels, 636 met only the inner one and four met the sole subset level. This is a numerical observation. The proof of nesting is separate from these numerical observations.

## 8. Reproduction and scope

~~~sh
python -B checks/flag_pencil.py 4 4 2,2 2,2 2,2 2,2
python -B checks/flag_pencil.py 4 5 4,2 4,1 2,1,1 2,1,1 1
python -B checks/verify_flag_pencils.py
python -B checks/verify_flag_pencils.py --census
python -B -m checks.verify_curve_euler
~~~

The command line lists the positive corners only. Both flag and step numbers are one-based. The Python output orders levels, swaps and branch counts **innermost first**, reversing the convention used in this note. The first integer is the plane dimension and the second is the width of the box.

* [The calculator](../checks/flag_pencil.py) uses §1 for each prefix. Its localization check uses §4 and decreases the first root at the moving vertex by one, subtracting the original sum. This is equivalent to the independent last-root check of §7 by linearity and symmetry.
* [The tests](../checks/verify_flag_pencils.py) compare total ramification from the two constructions and the full output after duality. On 19 controls there were 131 moving steps. In the two four-plane enumerations of [Profiles §4](Profiles.md) there were 250 inputs with multiple off-diagonal orbits. All 2,049 moving corners agreed. Of these, 1,095 pencils have full group by the formula and 954 are disconnected. None shows a missing sign inside a component. The earlier K-Pieri formula for special problems agrees on 402 moving choices.
* [CurveEuler](CurveEuler.md) gives a third derivation of the weighted formula, references for the geometric and K-theoretic ingredients and a separate fixed-point verification on 83,332 lists of total area one below the rectangle.

For precedent on using a moving pencil to obtain transpositions see [Martín del Campo, Sottile and Williams on four-planes](https://armj.math.stonybrook.edu/pdf-Springer-final/022-0221.pdf#page=5). The [earlier project on special conditions](../GENUS.md) treats pencils in a single Grassmannian input. A general line in that input can be described by fixing the two neighboring steps as here. The geometry above allows an arbitrary partition at each flag. Numerical calculations check formulas and implementations. They do not prove the classification or establish priority.
