# Which input gives the most branching?

We use ordinary Schubert numbers $D$ and the lowered list $b$ from the [main theorem](../GENUS.md). This proof concerns a **fixed** top problem $a$ on $\mathrm{Gr}(k,k+m)$. Its solution count is $d=D(a)$. Every choice of a moving slot has its own general pencil.

## Two consequences of the formula

**Ordering and ties.** Choose slots of sizes $x>y$ and write $c$ for the other parts. Set
$$
d'=D(x+1,y-1,c),\qquad \Delta=d-d'.
$$
Then
$$
g_x\ge g_y,\quad B_x-B_y=2(g_x-g_y),\quad
\boxed{\quad B_x>B_y\quad\Longleftrightarrow\quad \Delta\ge2.\quad}
$$
Equal sizes give equal answers by symmetry. The strictness test requires **unequal** sizes. For instance, with six ones in a $2\times3$ rectangle, transferring a unit lowers the degree from five to three, but all slots are equivalent. If $x=m$, the shifted degree is zero and strictness amounts to $d>1$. See [one_input_order](../Schubert/BKPTheorem.lean).

**Minimum number of branch values.** For a given moving index, lower its part by one. Delete zero parts. Remove each part $m$ and decrease the rank by one for each such removal. Let $r$ be the remaining rank and $n$ the remaining number of parts. Then $g>0$ precisely in the following two cases.
* $r\ge3$ and $n\ge r+2$.
* $r=2$, $n\ge5$, and none of the remaining parts equals $m-1$.

In all other cases $g=0$, equivalently $B=2d-2$. This test needs just the list. The Lean proof [classify](../Schubert/BKPClassify.lean) allows any list of weight $km-1$, including arbitrary zero padding. The [geometric corollary](../Schubert/BKPMinimal.lean) uses the actual pencil. In these two statements, $r$ denotes the rank **after** the deletion appropriate to that statement. In particular, do not delete a maximal moving part before lowering it.

## 1. A one-box calculation on horizontal strips

Work with partitions in the $k\times m$ rectangle $R$. Use matrices indexed by shapes, with rows for starting shapes. Let $H_p$ count horizontal strips of size $p$ and let $W$ count a single box with weight its row number minus one, numbering from the top at one. Let $E_p$ count a strip of size $p+1$ with weight the number of rows it meets minus one. In particular $E_0=0$. Write
$$
P(c)=\prod_j H_{c_j},\qquad
F(c)=\sum_j H_{c_1}\cdots H_{c_{j-1}} E_{c_j} H_{c_{j+1}}\cdots H_{c_s}.
$$
The empty product is the identity and $F(\varnothing)=0$. The weight in $E_p$ is the absolute value of the first correction in [Lenart's K-Pieri rule, Buch–Ravikumar (6)](https://arxiv.org/pdf/1005.2605#page=9). All arguments in this note use only the matrices. The K-theoretic interpretation is explained separately in [BranchEuler](BranchEuler.md).

Two local identities suffice.
$$
H_1H_p=H_pH_1,\qquad E_p=WH_p-H_pW+H_pH_1-H_{p+1}.
$$
For a combined horizontal strip, putting the singleton first or last has one choice in each occupied row. The weighted row sums agree. If the combined strip repeats a column and either order is possible, there is exactly one repeated column. The singleton goes into the upper of the adjacent rows when added first and into the lower when added last. The two weights differ by one and the extra term cancels. If neither order is possible and the strip is nonhorizontal, all terms vanish. The [local proof](../Schubert/BKPLocal.lean) uses interlacing to check that both orders exist in the repeated-column case whenever one does.

Moving the weighted box through $P(b)$ telescopes. At the empty partition $W$ contributes zero. At $R$ the only possible final box is in row $k$, with weight $k-1$. Consequently, for $h=D(b,1)$ and $q_j=D(b+e_j)$,
$$
F(b)_{\varnothing,R}=(s-k+1)h-\sum_j q_j,\qquad
g(b)=1+F(b)_{\varnothing,R}-h .
$$
[The formal weighted-path theorem](../Schubert/BKPFormula.lean) sums over the actual trails, with one enlarged step. This derives the numerical identity without presupposing any $K$-theory presentation in Lean.

## 2. A nonnegative expression for the difference

Assume $k\ge2$. Put $\lambda=(x-1,y)$ and $\mu=(x,y)$. Subtract the contributions of the first two steps for the relaxed problems $(x-1,y,c)$ and $(x,y-1,c)$. The first strip has no excess contribution. In the [second strip](../Schubert/BKPPair.lean) the common endpoints cancel. For the ordinary terms only $\lambda$ remains. For the enlarged terms only $\mu$ remains. Thus
$$
g_x-g_y=F(c)_{\lambda,R}+P(c)_{\mu,R}-(H_1P(c))_{\lambda,R}.
$$
The same ordinary calculation starting from the unlowered pair gives
$P(c)_{\mu,R}=\Delta$, including $x=m$ by [the full-width argument](../Schubert/BKPRaised.lean).

Mark a one-box step in row $i$ when some row strictly above $i$ is still shorter than $m$. Write $U$ for the matrix counting such steps. At $\lambda$ the unmarked choice is exactly the step to $\mu$. No marked step ends at $R$. Entrywise,
$$
A_p=E_p+H_pU-UH_p\ \ge0.
$$
Indeed, when the combined strip is horizontal, its highest occupied row preserves its mark status because no earlier row changes. Each other occupied row loses at most one mark. When one column is repeated, suppose the upper singleton was marked. By interlacing, the new end of its row is bounded by an earlier unfinished row. The lower singleton is therefore marked. See [propagate_step](../Schubert/BKPPropagation.lean).

Replace each $E_p$ in the definition of $F$ by $A_p$, defining $J(c)$. Telescoping gives $J(c)=F(c)+P(c)U-UP(c)$. Hence
$$
\boxed{\quad g_x-g_y=J(c)_{\lambda,R}\ge0.\quad}
$$
This is [transfer](../Schubert/BKPBalance.lean), with a [path test](../Schubert/BKPSurplus.lean) for positivity. It also proves weak Schur-concavity of $g(b)$ under balancing two parts of a relaxed list. In rank one every pencil has degree one.

## 3. Exactly when a positive path exists

Here remove only full strips of **the remaining list $c$**, reducing $k$ accordingly. Use this reduced $k$ throughout this section. The four quantities $g_x,g_y,d,d'$ are unchanged by [deleting a common full strip](../Schubert/BKPDrop.lean). Order $c$ increasingly and put $n=|c|$. The degree-one cases $k=1$, $n<k$, and $k=2$ with $x=m$ give ties and $\Delta\le1$. For $k=n=2$ there is also always a tie. A final ordinary strip of given length determines its starting two-row shape, so $\Delta\le1$. A positive local transition is impossible when the upper target row is full in rank two, as verified in [the two-strip lemma](../Schubert/BKPFour.lean).

In the remaining cases let $L$ be the sum of the smallest $n+1-k$ entries of $c$ and write $A=m-x$, $B=m-y$. We have the sharper purely numerical test
$$
J(c)_{\lambda,R}>0\quad\Longleftrightarrow\quad L>A
\quad\Longleftrightarrow\quad P(c)_{\mu,R}>1.
$$

**Necessity.** In any filling of $R$, after those first $n+1-k$ steps the first row is full. Each of the remaining $k-1$ steps adds at most one box per column. If $L\le A$, a path counted by $F(c)_{\lambda,R}$ must use its extra box during the initial segment and place all the boxes of that segment in row one. The enlarged step has weight zero. Thus $F(c)_{\lambda,R}=0$ and $J(c)_{\lambda,R}=0$. From $\mu$ the initial steps likewise have no choices. At each subsequent step the full rows above and the zero rows below leave at most one row undetermined. Its length is fixed by the total size. See [tight and tight_unique](../Schubert/BKPTight.lean).

**Sufficiency.** Suppose $L>A$. Let $t$ be the smallest strip size, $a$ the remaining increasing list, and $s=n-1$. To extend a shape $z$ to $R$ by sizes $a$, its area plus the sum of the sizes must be $km$. For each $u$, the gaps in the first $k-u$ rows must fit within the first $s-u$ sizes, interpreting negative indices as zero. These conditions suffice. Greedily fill an initial strip into the highest available rows in interlacing order. If the old prefix gaps are $G_j$, the new ones at positive $j$ are $\max(G_j-t',G_{j-1})$, where $t'$ is the strip just added. The inequalities for the shorter list follow using the nondecreasing sizes. See [room_fill](../Schubert/BKPRoom.lean).

For $k\ge3$ use the following endpoint after the first step from $\mu$.
$$
u=\min(t-1,A),\quad v=\max(1,t+1-B),\quad
z=(x+u,\ y+t-u-v,\ v).
$$
The second entry lies between $y$ and $x-1$, and $1\le v\le y$. Viewed from $\lambda$, the strip touches the first and third rows. Its last box can be put in the third row with the second still unfinished. The initial box in the first row has no mark. The [local positivity lemma](../Schubert/BKPPositive.lean) gives $A_t(\lambda,z)>0$. For the residual list, the first gap is $\max(0,A+1-t)$, which fits because $L>A$. For two rows, when $v=1$ the remaining $k-2$ largest sizes are all at most $m-1$. When $v>1$ the sum of the first two gaps is $A+1\le t$, which fits within the nonempty initial segment of $a$. Longer prefixes follow from total size and the width bound.

For $k=2$ we have $n\ge3$ and $A\ge1$. Set $u=\min(t-1,A-1)$, $z=(x+u,y+t-u)$. Since $3t\le A+B$ and $A<B$, the second entry is at most $x$. The first row remains unfinished and a final box in row two gives positive weight, even in the repeated-column case. The first gap $\max(1,A+1-t)$ fits by $L>A$ and $n\ge3$.

In both cases $z/\mu$ is an ordinary strip. A second choice comes from moving one box upward from the last contributing row, to row one if it has space, and otherwise from row three to row two. It still interlaces $\mu$. Moving this box weakly decreases every prefix gap, so the second endpoint also admits a completion. The [opening construction](../Schubert/BKPOpening.lean), [explicit witnesses](../Schubert/BKPThreshold.lean) and [strict comparison](../Schubert/BKPStrict.lean) prove the two strict inequalities. Passing back to arbitrary ordered input slots proves the theorem.

## 4. Detecting genus zero without any degree calculation

By [pruning](../Schubert/BKPPrune.lean) assume $s$ positive parts strictly below $m$ of sum $km-1$, with the adjusted rank again denoted by $k$. For $k=1$, $s\le k+1$, or $k=2$ with an entry $m-1$, raise a suitable entry to make a degree-one problem. In the last case raise the entry $m-1$. The genus is zero by the pencil theorem. The empty list uses a padded zero. In rank two with four parts, sort them decreasingly. The largest two sum to at least $m$. Repeatedly transfer a unit from the second to the first until the first is $m-1$. The two-strip vanishing in Section 3 shows the genus stays unchanged. See [low_rank and four_zero](../Schubert/BKPLow.lean).

In every remaining case take a largest part $P$ and a smallest part $q$ and compare slots $x=P+1$, $y=q$. Write $c$ for the other $n=s-2$ parts, sorted increasingly. We are in the nontrivial range of Section 3. If $L\le m-P-1$, then $q\le L$ and $P+q+1\le m$. Bounding the largest $k-1$ parts of $c$ by $P$, we get
$$
km=P+1+q+L+\sum_{\text{last } k-1}c_j
   \le m+q+(k-1)P<km,
$$
a contradiction. The comparison is strict. The genus of the other pencil is nonnegative, so the present one is positive. See [Extremes](../Schubert/BKPExtremes.lean).

## Independent checks and boundaries

The [geometric audit](BranchOrderAudit.md) relates $g_x-g_y$ to $\Delta-\chi(\mathcal O_C)$ for a two-row auxiliary curve. The stronger lower bound $g_x-g_y\ge\Delta-1$ also has a [tableau proof](BranchGap.md) and a separate [Lean proof](../Gap.lean). The [order check](../checks/branch_order.py) includes a negative control. With starting shape $(2,2,1,0)$ in a $4\times3$ rectangle and remaining strips $(2,2,2)$, the first-row degree is two but the propagated difference is zero. This disproves the analogous strictness claim for arbitrary starting partitions. It does not come from a pair of special slots.
