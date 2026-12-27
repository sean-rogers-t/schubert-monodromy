# How much ambient space must a subset action occupy?

**Result.** Suppose a symmetric group on $N$ letters acting on $j$-subsets, $2\le j\le N/2$, occurs at any level of the wreath list for $\operatorname{Gr}(k,n)$. Then $n\ge 2N$. Equality forces four rectangles, up to empty conditions and duality. With three flags the lower bound rises to $3N$, $4N$ or $6N$ according to the corners available. Section 7 uses the [written classification](Full.md) and its identification of the nearest family. These are ordinary arguments for review, outside Lean.

The argument for the nearest family in §§1–5 uses [Primitive, §§1–5](Primitive.md), including the pair and exchange arguments, and the elementary semistable-category facts explained in [Full, §3.1](Full.md). It does not need the full wreath theorem, simultaneous independence of all the labels, or the determinant argument about nonconstant factors.

Use the inward star and notation of [Primitive](Primitive.md). Each condition on the original Grassmannian is imposed by a separate generic flag. Take the positive corners as marks unless otherwise specified. For semistability the sign convention and the simple-factor argument are those of [King, §3](https://www.math.uni-bielefeld.de/~sek/sem/stability/king.pdf#page=7). Assume a nearest displacement with **nonzero** transform $\beta$. Put $k=h_0$, $m=q_0$, $N=r+s$. Use $C$ for the smallest central coordinate of any nonzero Schur representation on this star with Euler square at most zero. This avoids a conflict with the exterior vector $c=q-b$. Then
$$
 \boxed{\quad k\ge x_0+\beta_0+(r-1)C,\qquad
              m\ge y_0+\beta_0+(s-1)C.\quad}                 \tag{1}
$$
Here $\beta_0\ge C$. In particular $k\ge Cr$ and $m\ge Cs$. Always $C\ge2$, and $C\ge3$ with at most three arms. In fact $C$ is realized by an isotropic Schur representation, as shown below.

For an ordinary Grassmannian in the equality case $k+m=2N$, the input consists of exactly four copies of $(s^r)$ and any number of empty partitions. More generally there is an explicit classification for $k+m=CN$ on the chosen star.

## 1. The two weights and the exchanged labels

Fix $L=T_H$ and $W=V/L$. Call the representations labeling the $r$ quotients of $L$ and the $s$ subobjects of $W$ the letters $E_i$, all of dimension $\beta$. We consider one family of $N$ letters at a time. The two weights in the convention that subobjects have nonnegative weight are
$$
     \sigma(u)=\langle u,\beta\rangle,\qquad
     \tau(u)=-\langle\beta,u\rangle .
$$

Any two letters in this family can occupy opposite sides. If they start on the same side, exchange one with any letter on the other side using Primitive §5. At an opposite occurrence, say $E_i$ is a quotient and $E_j$ a subobject, a morphism $E_i\to E_j$ would give a morphism $L\to W$. Since $L\perp W$ and $Q(\beta)=0$, we have $E_i\perp E_j$. Reversing the corresponding edge gives the reverse perpendicularity. Furthermore some Galois element exchanges these two letters since the ordered nearest pair and its reverse have the same displacement and belong to one orbit. The two labels are the quotients of the endpoints by their intersection. This proves both perpendicularities and pairwise conjugacy for any two letters, including in complete components.

Pairwise genericity also follows by the two independent incidence factors for opposite labels in Primitive §5, or directly by the pair incidence for the transformed problem. This asserts joint generality for a pair up to adapted bases.

For any subobject letter $E_j\subset W$, we have $\operatorname{Hom}(L,E_j)=0$ and $\langle t,\beta\rangle=0$, so $L\perp E_j$. Likewise a quotient letter $E_i$ of $L$ satisfies $E_i\perp W$. Restricting the first differential shows that $L$ is $\sigma$-semistable. Projecting the second differential to any quotient of $W$ shows that $W$ is $\tau$-semistable. Pairwise perpendicularity gives both semistabilities for every letter. The table of Primitive §3 gives
$$
       \sigma(\alpha)=0,\qquad \tau(q-y)=0.
$$
Consequently $H_*\subset L$ is $\sigma$-semistable and $V/H^+$, a quotient of $W$, is $\tau$-semistable.

The maps to and from these last two objects really are surjections and injections. For the original edge $H,P$ write $A=H\cap P$. In $(H+P)/A=(H/A)\oplus(P/A)$ the two transformed spaces are $B_H\oplus Y_P$ and $Y_H\oplus B_P$. Their intersection is $Y_H\oplus Y_P$. Since $H_*/A=B_H$, we get a surjection from $H_*$ onto the outgoing letter $B_H/Y_H$. Since $H^+/A=(H/A)\oplus Y_P$, the incoming letter $B_P/Y_P$ injects into $V/H^+$. Every letter on its respective side occurs in such an edge. These are morphisms in the indicated semistable categories.

## 2. Separating the simple factors

For every letter $E_i$ choose a simple subobject $S_i$ in the $\sigma$-semistable category. If $i\ne j$, then $S_i$ cannot occur anywhere in a composition series of $E_j$ in that category. Indeed any factor $D$ is a quotient of a weight-zero subobject $U\subset E_j$. Restrict $E_j\perp E_i$ to $U$ to get surjectivity of the differential. Its Euler value is zero, hence $\operatorname{Hom}(U,E_i)=0$. A quotient of $U$ has the same Hom vanishing toward $E_i$, whereas $S_i$ injects into $E_i$.

Each $S_i$ is Schur. Its Euler square cannot be positive. Otherwise it would equal one, making its base-change orbit open by the orbit dimension formula. There is only one open orbit in the irreducible representation space of this dimension. Thus a Galois conjugate inside another letter would be isomorphic to $S_i$, contradicting the preceding paragraph. This also shows that the chosen factors cannot be defined over the constant field. In fact $Q(\dim S_i)=0$. Sum $\langle \dim S_i,-\rangle$ over the dimensions of the simple factors of $E_i$. The total is $\sigma(S_i)=0$. Every nonisomorphic factor contributes at most zero by Hom vanishing between distinct simples, and every isomorphic one contributes $Q(\dim S_i)\le0$. At least one is isomorphic, proving the assertion.

Dually choose a simple **quotient** $D_i$ of each letter in the $\tau$-category. It does not occur in any other letter. To check the orientation, any $\tau$-factor of $E_j$ is a subobject of a weight-zero quotient $R$ of $E_j$. Projection of $E_i\perp E_j$ gives $E_i\perp R$ by the zero pairing, hence there is no nonzero morphism from $E_i$ to that factor. The quotient $D_i$ admits such a map. The same open-orbit argument and the sum of $\langle -, \dim D_i\rangle$ over the factors show $Q(\dim D_i)=0$.

Choose the $S_i$ by conjugating a single one, so their dimensions all equal $\delta$. Similarly write $\epsilon$ for the common dimension of the chosen $D_i$. The choices need no equivariant simultaneous labeling. All $r$ quotient letters of $L$ are quotients of $H_*$ in the $\sigma$-category. Count the entire composition series of one of them and the $r-1$ distinct chosen simples from the others. All these contributions occur in $H_*$. The dual argument uses the $s$ subobject letters in $V/H^+$. We obtain the vertexwise inequalities
$$
     \alpha\ge\beta+(r-1)\delta,\qquad
     q-y\ge\beta+(s-1)\epsilon .                              \tag{2}
$$
Since $\delta_0,\epsilon_0\ge C$ and $\beta\ge\delta$, this proves (1). It also proves
$$
      k+m\ \ge\ CN+x_0+y_0+2(\beta_0-C).
$$

## 3. Equality forces the input partitions

Suppose the original problem is ordinary, represented by all marked rows or by the positive corners of the partitions. Thus $h,q$ increase weakly on each arm, and a mark at row $j$ has $h_v=j$, $q_v=m-\lambda_j$. Suppose $k+m=CN$. Formula (1) gives
$$
     k=Cr,\quad m=Cs,\quad x_0=y_0=0,\quad\beta_0=C.
$$
The representation $V/H$ is general up to bases and has injective arrows by monotonicity of $q$. A subobject with zero center vanishes, so $Y=0$. Hence $L=H_*$ and $H^+=H$. Each letter embeds in $V/H$ at some occurrence on the incoming side, so its arrows are injective. In particular $\beta$ increases weakly on each arm.

Take the combined map from $H_*$ to the direct sum of its $r$ quotient letters. Its image is in the $\sigma$-category and surjects onto each letter. The same counting as in (2) gives image central dimension at least $rC$, hence exactly $rC$. The kernel has center zero and vanishes since $H_*$ has injective arrows. Dually the combined map from the direct sum of the $s$ incoming letters into $V/H$ has image of central dimension $sC$ by the $\tau$-argument. Its source has injective arrows, so it too has zero kernel. Thus
$$
        d=r\beta-\alpha\ge0,\qquad e=q-s\beta\ge0,\qquad d_0=e_0=0.
$$
By the pairing table and $\langle\alpha,x\rangle=0$,
$$
      \langle d,\beta\rangle=0,\qquad
      \langle\alpha,e\rangle=0,\qquad
      \langle\alpha,x\rangle=0 .
$$
For the middle equality use $n-t=q+x$ and $t=\alpha$. Along an arm index the marks $i=1,\ldots,l$ and append the center at $l+1$. Take the initial value of $\alpha$ on each arm to be zero. The first equation sums the terms $-d_i(\beta_{i+1}-\beta_i)$. The next two sum the terms $(\alpha_i-\alpha_{i-1})e_i$ and $(\alpha_i-\alpha_{i-1})x_i$. Every term of each sum has the same weak sign. Thus $d_i=0$ just before a strict increase of $\beta$, and $e_i=x_i=0$ at every strict increase of $\alpha$.

For each intermediate positive value $p<C$ of $\beta$ on this arm, its last occurrence has $\alpha_i=rp$. At the first mark where $\alpha$ attains $rp$, the inequality $\alpha\le r\beta$ and monotonicity force $\beta=p$ there too. This is a strict increase of $\alpha$, so $x_i=e_i=0$ there. Thus a mark has $h_i=rp$ and $q_i=sp$, giving
$$
                      \lambda_{rp}=s(C-p).
$$
Consequently, for successive distinct values $0=p_0<p_1<\cdots<p_a<C$ on this arm, rows $rp_{j-1}+1$ through $rp_j$ contain at least $s(C-p_j)$ boxes each. Summed over the arms these forced boxes already have total area
$$
 rs\sum_{\mathrm{arms}}\sum_j (p_j-p_{j-1})(C-p_j)
                  = rs(C^2-Q(\beta))=rs C^2=km .
$$
The first equality is summation by parts in the Euler form. Thus all the displayed lower bounds are exact and all remaining rows are zero. Equivalently, after dropping redundant steps, the marks on this arm are precisely the ambient dimensions $p_j N$ with required intersections of dimension $p_j r$.

In particular if $k+m=2N$, then $C=2$. The only possible intermediate value is $1$, and each arm attaining it contributes one unit to $C^2-Q(\beta)=4$. Hence exactly four arms contribute, giving four copies of $(s^r)$ as claimed. This converse example is the four-plane model in Primitive §6.

## 4. The sharp constant and the other equality shapes

Count only arms with at least one vertex off the center. Let $L_i$ count the steps from an initial zero to the center on arm $i$, one more than the number of off-center vertices. For a fixed positive central coordinate $z$ the minimum possible sum of squared steps on an arm of length $L$ is
$$
 A_L(z)=Lq^2+(2q+1)t,\qquad z=Lq+t,\quad 0\le t<L.
$$
Indeed any two integer steps differing by at least two can be brought one closer to their mean. The star identity gives $2Q\ge(2-f)z^2+\sum_i A_{L_i}(z)$ for $f$ arms. In particular $A_L(z)\ge z$.

For $f\ge4$, $C=2$. For $f\le2$ there is no nonzero vector of nonpositive square. With three arms sort $L_1\le L_2\le L_3$. Cauchy's inequality requires $\sum_i 1/L_i\le1$. The following table lists every remaining case. Its last column lists the intermediate positive values of $\beta$ on each arm at equality. Repeated positions and empty steps are omitted.

| Arm lengths | $C$ | Intermediate values, one set per arm |
|---|---:|---|
| $L_1\ge3$ | 3 | $\{1,2\},\{1,2\},\{1,2\}$ |
| $L_1=2,\ L_2\ge4$ | 4 | $\{2\},\{1,2,3\},\{1,2,3\}$ |
| $L_1=2,\ L_2=3,\ L_3\ge6$ | 6 | $\{3\},\{2,4\},\{1,2,3,4,5\}$ |

For three arms $z\ge3$. With $L_1=2$ the squared-step sum at $z=3$ is at least $5+3+3>9$. With $L_1=2,L_2=3$ the sums at $z=4,5$ are at least $8+6+4>16$ and $13+9+5>25$. At the indicated first possible $z=C$, equality forces each arm to attain its squared-step minimum. This gives the last column.

These minima are Schur. For $C=2$ use four distinct lines in a plane. For $C=3$ use two opposite full flags and a third flag starting with a line having no zero coordinate in the resulting basis. For $C=4$ use opposite full flags and a two-plane with all Plücker coordinates nonzero. The opposite flags force an endomorphism to be diagonal. After adding a scalar to make it invertible, preservation of the two-plane makes all pair products of the diagonal entries equal, hence forces a scalar.

For $C=6$ use a full flag and an opposite partial flag of dimensions $2,4$. Their common endomorphisms are block diagonal on three two-spaces, preserving one line in each. For the third arm take the image of a three-space $U$ under three surjections to those two-spaces. Prescribe their kernels and the inverse images of the distinguished lines to be three full flags in $U$ as in the $C=3$ case. The combined map is injective. Preservation of its image forces a scalar on $U$, and surjectivity on the three factors forces the same scalar everywhere. Repeating dimensions or inserting zero vertices accommodates any extra steps. These constructions have square zero by the step formula.

For ordinary inputs the most useful star for this table retains just the end of each positive run of equal row lengths. The statement concerns a nonzero transform on the star being used. Removing redundant vertices preserves the central solution action, while the raw auxiliary vectors may change.

## 5. Converses in the three-arm cases

The three-flag $C=3$ example is [Profiles, §2](Profiles.md). The $C=4,6$ equality shapes reduce to these same known models. In all four cases a general solution set has degree $\binom Nr$ and the full symmetric action on $r$-subsets.

For $C=4$, two opposite flags in dimensions $N,2N,3N$ give a decomposition into four $N$-spaces $V_i$. The incidence inequalities force $H=\bigoplus R_i$ for $r$-spaces $R_i\subset V_i$, by imposing complementary prefix and suffix bounds. Let $G$ be the remaining $2N$-space and $p_i:G\to V_i$ the projections. A candidate $U=G\cap H$ has dimension at least $2r$. Any two projections together are injective on $G$, so $\dim U=2r$ and $p_i U=R_i$. Equivalently $U$ meets the four general $N$-spaces $\ker p_i$ in $G$ in dimension at least $r$. Conversely any such $U$ recovers $H$ by this formula.

For $C=6$ put the flag in dimensions $2N,4N$ opposite the flag with all five steps $N,\ldots,5N$. This gives three $2N$-spaces $V_i$, each with a distinguished $N$-space $F_i$. Now $H=\bigoplus R_i$ with $\dim R_i=2r$, $\dim(R_i\cap F_i)\ge r$. Let $G$ be the remaining $3N$-space and $p_i:G\to V_i$ its projections. The kernels $K_i$ are complementary $N$-spaces in $G$. For $U=G\cap H$, each $U\cap K_i$ has dimension at least $\dim U-2r$, so $3(\dim U-2r)\le\dim U$. Since $\dim U\ge3r$, equality holds. Then $p_iU=R_i$, and $U$ meets the flags $K_i\subset p_i^{-1}F_i$ in dimensions at least $r,2r$. Conversely those conditions on a $3r$-space $U$ give $\dim(U\cap K_i)=r$ by complementarity, hence the required $R_i$ and $H$.

In both reductions a frame of $G$ makes the $p_i$ independent generic matrices on a common source, up to the open condition of injectivity of their combined map. Choosing frames adapted to the opposite flags adds only rational parameters. The projections with specified kernels, or specified kernels and inverse images of $F_i$, are choices of quotient isomorphisms preserving the indicated steps. Thus the reduced flags are independent general and the extra parameters are purely transcendental. This transfers the entire permutation action. In the smaller models the ambient space splits into $N$ summands indexed by eigenlines, compatibly with all specified flag spaces. Taking the displayed quotients carries that splitting to the $V_i$ and the reconstructed $H$. A nearest exchange therefore has displacement $\beta$ with exactly the entries of the table on the corner star. There $h=r\beta,\ q=s\beta$, so $Q(\beta)=0$ makes the canonical transform unchanged. Removing one summand or adding one gives the rectangle sizes $r,s$.

The $N$ central summands are intrinsic. They are precisely the minimal nonzero intersections of nonempty collections of solution planes. These intersections are subset sums, and the intersection of the subsets containing a specified letter is that singleton.

## 6. Scope and checks

The nonzero-transform hypothesis matters for natural symmetric actions. In the $3\times3$ box the partitions $(1),(1,1),(2,1),(2,1)$ have degree three. Multiplying the first two gives $(2,1)$ and $(1,1,1)$, and their complementary coefficients in the square of $(2,1)$ are two and one. The rank bound gives the natural $S_3$. Although the ambient dimension is $2\cdot3$, this is a zero-transform example. A nonzero transform would require $r+s=3$ and both $2r,2s\le3$, impossible.

As a numerical check I computed the top LR degrees for all four equality shapes at $(r,s)=(1,1),(1,2),(2,1)$ using the repository calculator. Each gave $2,3,3$ respectively. The numerical checks are separate from the proofs above.

## 7. Extension to a non-natural factor at any level

This deduction uses the strengthened conclusion of [Full, §7](Full.md) identifying the nearest families in the recursion. Let $(N,j)$ with $2\le j\le N/2$ occur **anywhere** in the ordered wreath list of an ordinary problem. Use the star of positive corners of the original input, with constant $C$ as above. Then
$$
               k+m\ge CN.
$$
Equality forces that factor to be the **only** level, with exactly the input shapes of §§3–4 for $r=j,s=N-j$ or the reversed orientation. In particular the universal minimum $2N$ for a non-natural subset factor is attained only by the four rectangles. This goes beyond the statement about the current nearest family. The key is to rule out a nontrivial projection from the preceding level onto an equality model.

### 7.1. Passing two zero pairings through normalization

Let $T\subset V$ be a finite positive subproblem on a star with strictly increasing ambient marks along each arm, followed by the center. Write $U=V/T$, $t=\dim T$, $u=\dim U$. Consider any subobjects $I\subset T$, $X\subset U$ with
$$
             \langle I,U\rangle=\langle T,X\rangle=0,             \tag{3}
$$
using objects in the Euler form to denote their dimensions. Normalize the central conditions for $T$ and retain the positive corners. They form a **subsequence** of the original marks. By [the normalization lemma](Algorithm.md), every central solution for those corners satisfies all old inequalities and lifts by choosing successive subspaces. Finiteness forces uniqueness and saturation at strict rises. The compressed star is still generic since forgetting the extra steps and frames is dominant. Its incidence has the same finite nonempty central solution set. In particular the restricted solution is perpendicular to its quotient by the generic single-incidence argument. Indeed the normalized partition on an arm is
$$
    \lambda'_\ell=\max_{i:\ t_i\ge\ell}(u_0-u_i)
$$
with the center included. A strict drop after row $\ell$, taking the next part to be zero beyond the last row, requires a mark with $t_i=\ell$ and $u_i=u_0-\lambda'_\ell$. It is unique by strict increase of the ambient dimensions.

Write these retained indices as $b_1,\ldots,b_a$ and append the center as $b_{a+1}$. Start with a formal mark $b_0$ of dimension zero. Along this list the prescribed ranks and the complementary ranks strictly increase from one positive corner to the next. The last prescribed rank can already equal the central rank. The complementary rank strictly increases on passing from the last positive corner to the center. For any original position with $t_i>0$, if $h$ is the first index with $t_i\le t_{b_h}$, the formula gives
$$
                          u_i\ge u_{b_h}.                         \tag{4}
$$
At a strict increase of $t_i$ the chosen $T_i$ equals $T_0\cap F_{n_i}$. Otherwise the Grassmannian of choices over the previous step would have positive dimension, and all choices extend, contradicting finiteness. In particular $U_i\to U_0$ is injective at every such increase. Every retained positive corner is a strict increase of $t_i$, since an earlier mark with the same rank would give a stronger bound.

Use bars for restriction of $V,T,U$ to the retained star, composing arrows. The retained ambient arrows are generic since an arbitrary injection factors through spaces of intermediate dimensions. The extra flags and frames have rational parameter spaces over the retained data. At the retained marks form the saturated subobjects $\bar I_j=I_0\cap T_{b_j}$ and $\bar X_j=X_0\cap U_{b_j}$, with the latter spaces viewed in $U_0$. Their central spaces are $I_0,X_0$. We claim that these are the actual restrictions of $I,X$ and that (3) still holds.

For $I$, fix a unit of dimension $\ell$ on an arm, $1\le\ell\le\dim I_0$. Let $i$ be the first original position with $\dim I_i\ge\ell$ and $j$ the first retained position with $\dim\bar I_j\ge\ell$, allowing the center in both lists. For $h$ from (4) one has $T_i\subseteq T_{b_h}$ by nesting and the rank comparison. Hence $h\ge j$ and
$$
                          u_i\ge u_{b_h}\ge u_{b_j}.
$$
Summation by parts writes the Euler form as the center term plus the sum of $u_i-u_0$ over all these units and arms. Consequently
$$
          0=\langle I,U\rangle\ge\langle\bar I,\bar U\rangle\ge0.
$$
The last inequality follows from $\bar T\perp\bar U$ for the normalized finite problem. All unit comparisons are equalities. Thus $h=j$ and $n_i=t_i+u_i\le t_{b_j}+u_{b_j}=n_{b_j}$, so $i\le b_j$. This proves $\dim I_{b_j}=\dim\bar I_j$ throughout.

For $X$, write $\xi_i=\dim X_i$. At every position $b_{j-1}<i\le b_j$ with strict increase of $t$, the space $U_i$ injects into $U_0$ through $U_{b_j}$, giving $\xi_i\le\dim\bar X_j$. Summing the terms $-(t_i-t_{i-1})(\xi_0-\xi_i)$ along each arm and including the center term gives
$$
          0=\langle T,X\rangle\le\langle\bar T,\bar X\rangle\le0 .
$$
For the last inequality project the differential for $\bar T,\bar U$ to the quotient by $\bar X$. Equality at each positive coefficient gives $\xi_{b_j}=\dim\bar X_j$ at all retained corners. This proves the claim even when $u$ decreases on discarded steps.

### 7.2. A projection onto an equality model has degree one

Suppose $H\mapsto T$ is an equivariant surjection of finite generic solution sets on the same ambient arrows, with $I=H\cap T$, $X=(H+T)/T$ satisfying (3). Suppose the normalized corner problem for $T$ is an equality model of §§3–5. In that case $\bar V$ splits as a direct sum of $N$ letters of dimension $\gamma$ with $\gamma_0=C$ and $\gamma$ strictly increasing along the retained arrows. All $\bar T$ are precisely the sums of $r$ letters and $\bar U$ identifies with the complementary sum.

Each letter is simple for both weights formed using $\gamma$. Indeed a $\sigma$-simple subobject as in §2 has central dimension at least $C$, hence equal to $C$. Its dimension $d$ satisfies $\langle\gamma-d,\gamma\rangle=0$. Since $\gamma-d$ has zero center and $\gamma$ increases strictly, $d=\gamma$. For a $\tau$-simple quotient the kernel has zero center and vanishes by injectivity. The letters are pairwise nonisomorphic and mutually perpendicular.

By §7.1 the actual restrictions of $I,X$ have zero pairings with the compressed complementary objects. Hence they are subobjects of $\bar T,\bar U$ in the $\sigma$- and $\tau$-categories respectively. A subobject of a direct sum of pairwise nonisomorphic simples is the sum of a subset of those simples. Thus $\bar I,\bar X$ each select letters. The restriction of $H$ modulo $\bar I$ is the graph of a morphism $\bar X\to\bar T/\bar I$ in the splitting of $\bar V$. This morphism vanishes by perpendicularity of distinct letters. In particular $H_0$ itself is a sum of a subset of the same $N$ central summands.

The Galois group acts on the summands as the full $S_N$ by the equality constructions. The central space determines the full solution. Thus the $H$-solutions are the entire orbit of a subset of fixed size. This subset must be nonempty and proper by surjectivity onto the $T$-solutions. The stabilizer of an $H$ induces the entire stabilizer of its subset. The only nonempty proper subsets fixed by this stabilizer are the subset itself and its complement. Hence the equivariant map to $T$ must be a bijection.

### 7.3. Application to the recursion

On passing through a complete nearest component, the map to its smaller problem satisfies (3). In the notation of Primitive §3 the dimensions are as follows. Here $T$ denotes the **component** solution, which may be the intersection or sum following the nearest transform.

| Case | $\dim T$ | $\dim I$ | $\dim X$ |
|---|---|---|---|
| $\beta=0$ | $a+2y$ | $a+y$ | $x$ |
| $\beta\ne0,\ r=1$, intersection | $a+2y$ | $a+y$ | $x+\beta$ |
| $\beta\ne0,\ s=1$, sum | $a+2y+2\beta$ | $a+y+\beta$ | $x$ |

The formulas follow by working modulo $H\cap P$ as in §1. Both zero pairings follow from the table in Primitive §3. All these maps have fibers of size at least two.

Run the degree recursion with positive corners at every step. Normalization keeps a subsequence of marks by §7.1, so the minimum possible $C$ cannot decrease, by the arm-length table. The central ambient dimension stays fixed. A non-natural level first becomes bottom either at the start or after deletion of a complete component level. Passing from $j$ to $j-1$ retains the same bottom letter set and leaves every higher level in place. At first exposure, the non-natural factor comes from a noncomplete nearest family and (1) applies. If equality holds, the star there has the original $C$ and the input there is an equality model. Sections 7.1–7.2 exclude a preceding complete-component projection. Thus this is already the original problem, and the equality models have only one level.

The ordered list is intrinsic among full wreath presentations. In fact the bottom partition is the finest invariant partition admitting a nonidentity element supported inside one part. A part meeting several bottom fibers contains those entire fibers by independent transitivity. Proper refinements within a fiber can only use singletons or complementary pairs by [Recursive, §7](Recursive.md). A nonidentity permutation of the letters on middle $j$-subsets with $j\ge2$ moves at least $2\binom{2j-2}{j-1}\ge4$ points, by considering subsets containing exactly one of a moved letter and its image. Thus no nonidentity element is supported on one complementary pair. The induced order and degree on a bottom fiber determine $N,j$, and the action on those fibers recovers the rest by induction.

## 8. Relation to earlier work

**Both the four-rectangle family and the three equal two-step partitions appear explicitly in Vakil.** [Schubert induction, §§3.13–3.14, pp. 507–509](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=19) gives Derksen's example and the family on $\mathrm{Gr}(2r,2N)$. [§3.15, pp. 509–510, especially Figure 12](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=21) gives the three-flag family on $\mathrm{Gr}(3r,3N)$, its binomial degree and $S_N$ acting on $r$-subsets. He constructs the solutions from sums of transverse three-spaces. This is the family used in [Profiles, §2](Profiles.md). The $C=3$ construction there should cite §3.15 explicitly. [Fehér and Matszangosz, §§2 and 7](https://arxiv.org/pdf/1401.4638#page=3) give the four-subspace graph calculation and [its inward affine quiver interpretation](https://arxiv.org/pdf/1401.4638#page=17).

**The four affine vectors are classical.** [Magyar, Weyman and Zelevinsky, Multiple Flag Varieties of Finite Type, §3.2, pp. 8–10 of the preprint](https://arxiv.org/pdf/math/9805067#page=9), [journal version](https://doi.org/10.1006/aima.1998.1776), give the quadruple in the proof of Theorem 2.1, the three triples in (3.2), and the obstruction test in Lemma 3.5. They identify these as minimal imaginary roots. Their entries are *successive increments*, starting at zero and ending at the center, with zero increments removed. In the table powers denote repetition of an entry. The seed partitions use $r=s=1$.

| Type | Center $C$ | Increments on the arms | Schubert partitions at the seed |
|---|---:|---|---|
| $\widetilde D_4$ | 2 | four copies of $(1^2)$ | four copies of $(1)$ |
| $\widetilde E_6$ | 3 | three copies of $(1^3)$ | three copies of $(2,1)$ |
| $\widetilde E_7$ | 4 | $(2^2),(1^4),(1^4)$ | $(2,2),(3,2,1),(3,2,1)$ |
| $\widetilde E_8$ | 6 | $(3^2),(2^3),(1^6)$ | $(3,3,3),(4,4,2,2),(5,4,3,2,1)$ |

For $N=r+s$, multiply every part by $s$ and repeat each row $r$ times. An intermediate partial sum $p$ of an increment list gives a corner at row $rp$ of length $s(C-p)$, hence an ambient step $Np$. The dimension vectors for the ambient representation, subobject and quotient on the corner star are $N\delta,r\delta,s\delta$ for the given minimal root $\delta$.

There is also a close precedent for the *counting argument* with central dimensions. [Derksen and Weyman, The combinatorics of quiver representations, Corollary 7.11(b), proof on pp. 1121–1122](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/05/A.I.a.36.pdf#page=62) use an imaginary Schur factor of central dimension at least three in a stable decomposition when a triple multiplicity exceeds one. Their conclusion bounds the number of jumps using the codimension of a face of the Klyachko cone. That evidence supports crediting the method of counting central coordinates. The separate counts of mutually distinguished factors on the two sides of an exchange in §§1–2 have a different target.

### Prior results on the actions and degrees

The quiver literature contains the permutation covers underlying **all four** cases, including the last two.

* [Lusztig, Affine quivers and canonical bases, §6.6, pp. 153–154](https://www.numdam.org/article/PMIHES_1992__76__111_0.pdf#page=44) gives a principal symmetric-group covering. [§6.10, p. 157](https://www.numdam.org/article/PMIHES_1992__76__111_0.pdf#page=48) identifies the generic stable full filtration with an ordering of the summands, in his choice of orientation.
* For arbitrary acyclic affine orientations, see [Li and Lin, AR-quiver approach to affine canonical basis elements, setup and proof of Lemma 5.7, pp. 15–16 of the preprint](https://arxiv.org/pdf/math/0610032#page=15), [journal version](https://doi.org/10.1016/j.jalgebra.2007.09.023). The open locus in dimension $N\delta$ has $N$ pairwise nonisomorphic homogeneous regular simples. The authors describe the ordered covering and its identification with stable filtrations. A regular simple means a simple in the regular category.
* [Wu and Xiao, On Lusztig Sheaves for Tame Quivers, Lemma 1.4 and §1.7](https://arxiv.org/pdf/2610.29750#page=5), [§2, p. 8 just before §2.1](https://arxiv.org/pdf/2610.29750#page=8), explicitly describe the partial filtration cover with fiber $S_m/\prod S_{\lambda_i}$. Take $c=0$, $m=N$, and parts $r,s$. Their paper uses an algebraic closure of a finite field. It is particularly explicit about the cosets. The characteristic-zero argument below works directly.

Here is a short deduction for the ordinary input, to make the extent of this overlap precise. [Derksen–Weyman, Proposition 3.11](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/05/A.I.a.36.pdf#page=30) gives a weight for which a general representation of Schur dimension $\delta$ is stable. If $Q(\delta)=0$, the Schur orbits have codimension one, so independent general representatives are pairwise nonisomorphic. Stability gives Hom vanishing in both directions and the Euler form then gives Ext vanishing. By [Kac's canonical decomposition criterion, quoted as Theorem 2.13](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/05/A.I.a.36.pdf#page=14), the general representation of dimension $N\delta$ splits into such summands. Any $r\delta$-subobject has weight zero, hence belongs to that semistable category. It is exactly a sum of $r$ of the pairwise nonisomorphic simples. The variety of representations with the summands ordered is dominated by the irreducible space of ordered general summands and changes of bases. The ordering is intrinsic up to permutation, by Hom vanishing. Consequently the $N!$-sheeted ordering cover is connected and its group is $S_N$. Taking the quotient by $S_r\times S_s$ gives the subset action. On the inward star, passing to the marked flags and then full flags adds or removes rational frame and flag parameters, preserving this action. This deduction also explains why the general affine construction is close prior work even when an article never names the Schubert partitions.

There is an independent precedent for the **degrees**. [Knutson, Tao and Woodward, §6.2, p. 26](https://arxiv.org/pdf/math/0107011#page=26) state the binomial count for the inflated triple with boundary 010101 as an exercise. [Chaput and Ressayre, Bidilation of small Littlewood–Richardson coefficients, Theorem 3, pp. 1–2 of the preprint](https://arxiv.org/pdf/2206.03054#page=2), [journal version](https://doi.org/10.1090/ert/691), prove the binomial formula for every triple with seed coefficient two. Their $(p,q)$ is $(s,r)$ here. For the three triples above, the top product becomes $c_{\lambda,\mu}^{\nu^\vee}$ by complementing the third partition in the $C$-square. Rotated complementation commutes with the indicated bidilation into the $Cr\times Cs$ rectangle. The three seed coefficients can also be checked by enumerating LR tableaux. The targets are $(3,2,1)$, $(4,3,2,1)$ and $(6,5,4,3,2,1)$, respectively, all with coefficient two. A degree computation alone does not determine monodromy.
