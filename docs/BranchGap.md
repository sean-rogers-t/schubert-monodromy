# A tableau bound for the genus difference

Keep the notation of [BranchBalance, §§1–2](BranchBalance.md). In a $k\times m$ rectangle $R$ take $1\le y<x\le m$, $k\ge2$, and a list $c$ of sizes in $[0,m]$ with $x+y+|c|=km$, where $|c|$ denotes the sum. Write
$$
\lambda=(x-1,y),\qquad \mu=(x,y),\qquad
\Delta=P(c)_{\mu,R}=D(x,y,c)-D(x+1,y-1,c).
$$
Here $D$ counts ordinary rectangle fillings. Define
$$
\chi=(H_1P(c))_{\lambda,R}-F(c)_{\lambda,R}.
$$
The claim is **$\chi\le1$**. By the two-strip subtraction in [BranchBalance](BranchBalance.md),
$$
g_x-g_y=\Delta-\chi\ \ge\ \Delta-1,\qquad
B_x-B_y\ \ge\ 2(\Delta-1).
$$
This paper argument proves the lower bound in [BranchOrderAudit](BranchOrderAudit.md) directly from strip counts. The lower bound alone leaves open the tie for $\Delta=1$, established by [the order theorem](../Schubert/BKPTheorem.lean). For $k=1$ the two ordinary degrees are both one and both genera are zero.

## Reverse the trails

Reverse the steps and rotate the complementary shapes by $180^\circ$. A horizontal strip stays horizontal and meets the same number of rows. The new endpoint is
$$
T=\lambda^\vee=(m^{k-2},m-y,m-x+1).
$$
The singleton now comes last. Write $K(Y;b)$ for the ordinary number of trails from the empty shape to a partition $Y$ with strip sizes $b$. Equivalently, label each box by its step to get a tableau weakly increasing along rows and strictly increasing down columns. Such tableaux give back the trails by taking all entries at most each successive label.

For any partition $T$ and list $b$ with $|T|=|b|+1$, use two finite sets.

* $\mathcal H(T;b)$ consists of ordinary tableaux with sizes $(b,1)$ and shape $T$.
* $\mathcal F(T;b)$ enlarges exactly one step of $b$ by one. In its strip mark **one occupied row other than the highest**. A strip meeting $v$ rows gives $v-1$ choices.

Let $\chi(T;b)=\#\mathcal H(T;b)-\#\mathcal F(T;b)$. The original $\chi$ is $\chi(T;b)$ for $b$ the reverse of $c$. An empty step can be deleted since an enlarged zero step has no possible mark.

We may sort $b$ decreasingly. Here is a direct justification. For ordinary consecutive strips from $A$ through $Z$ to $B$, the independent bounds on the intermediate rows are
$$
l_i=\max(A_i,B_{i+1})\le Z_i\le u_i=\min(B_i,A_{i-1}).
$$
Use $A_0=m$ with $m$ large enough, and pad by zeros below. These inequalities are precisely the interlacings and imply $Z_i\ge B_{i+1}\ge Z_{i+1}$. Since $l_i+u_{i+1}=A_i+B_{i+1}$ and $u_1=B_1$, reflecting $Z_i$ to $l_i+u_i-Z_i$ swaps the sizes. Hence the ordinary matrices commute. The [local identity and telescope](BranchBalance.md) give, for $n$ entries,
$$
F(b)=WP(b)-P(b)W+nP(b)H_1-\sum_{j=1}^nP(b+e_j).
$$
Indeed the commutators $WH_{b_j}-H_{b_j}W$ in the local identity cancel at consecutive steps, and commuting $H_1$ through the other factors gives the term $nP(b)H_1$. This expression is symmetric in the entries. We construct the injection for sorted lists.

## Prefix sums and the last strip

Use $S_h(v)=\sum_{i=1}^h v_i$ with zeros appended. Say $T$ dominates $b$ if $S_h(T)\ge S_h(b)$ for all $h\ge1$, and strictly dominates if all these inequalities are strict.

Removing a last horizontal strip of size $t$ from $T$ means choosing
$$
0\le\alpha_i\le w_i=T_i-T_{i+1},\qquad |\alpha|=t.
$$
The preceding shape is $Y=T-\alpha$, by interlacing. If $t\le T_1=\sum_i w_i$, there is a unique choice $\alpha^*$ obtained by using the capacities $w_i$ from the bottom up. Since the capacity below row $h$ is $T_{h+1}$,
$$
S_h(T-\alpha^*)=\min\{S_h(T),S_{h+1}(T)-t\}. \tag{1}
$$
When $b=(a,t)$ is sorted, $S_h(a)\le S_h(b)$ and $S_h(a)+t\le S_{h+1}(b)$, including $h$ beyond the length. Thus (1) preserves both weak and strict dominance over the remaining list $a$.

For equal total sizes, $K(T;b)>0$ exactly when $T$ dominates sorted $b$. Necessity holds because the first $h$ letters can occur only in the first $h$ rows. For sufficiency, $t\le b_1\le T_1$, so (1) permits induction by removing the last strip, ending with the empty tableau. This also gives a fixed choice of filling whenever the count is positive.

## The injection

**Lemma.** If $|T|=|b|+1$ and $T$ strictly dominates sorted positive $b$, there is an injection
$$
\mathcal H(T;b)\ \hookrightarrow\ \mathcal F(T;b)\ \sqcup\ \{\star\}.
$$
If dominance holds with equality somewhere, replace $\{\star\}$ by the set of tableaux for the last prefix of equality, as described below.

**Splitting at equality.** If dominance fails, both sets are empty by the row bound on the first $h$ letters. Otherwise let $p$ be the last positive index of equality (the last saturated prefix), or $0$ if all inequalities are strict. Put
$$
T'=(T_1,\ldots,T_p),\quad T''=(T_{p+1},\ldots),
\qquad b'=(b_1,\ldots,b_p),\quad b''=(b_{p+1},\ldots).
$$
Here $p\le \operatorname{length}(b)$, since equality with $p>\operatorname{length}(b)$ forces $S_{\operatorname{length}(b)}(T)\ge |b|=S_p(T)$, so $T_p=0$ and no box can follow.

The letters through $p$ fill exactly the first $p$ rows. Enlarging one of these letters is impossible. Conversely any such upper tableau combines with any allowed lower tableau, since all lower labels are greater. In both sets this splits off the same factor of $K(T';b')$ choices. The lower problem still has one extra box and now has strict dominance, by subtracting the prefix equality. In particular
$$
\chi(T;b)=K(T';b')\,\chi(T'';b''). \tag{2}
$$
The empty prefix has one filling.

**Induction for strict dominance.** If $b$ is empty then $T=(1)$ and the single tableau goes to $\star$. Otherwise write $b=(a,t)$ with $t$ smallest. Swap the last two ordinary sizes $(t,1)$ to $(1,t)$ by the reflection above. Group the result by the final strip $\alpha$ of size $t$. Each group is $\mathcal H(Y;a)$ for $Y=T-\alpha$.

Within a group, use the splitting above for $(Y,a)$ and apply the induction hypothesis to its strictly dominant lower part. Every output except a star gives an element of $\mathcal F(Y;a)$, hence of $\mathcal F(T;b)$ by appending $\alpha$. These outputs are distinct since the last ordinary strip, the upper tableau and the inductive output are all recoverable. There is at most one exception per upper tableau. If $\alpha=\alpha^*$, (1) makes the whole group strictly dominant, so at most one exception goes to the global $\star$.

For any other $\alpha$ with an exception, let $i$ be the largest index with $\alpha_i<w_i$. This exists since $t\le b_1<T_1$. There is a $j<i$ with $\alpha_j>0$, since otherwise $\alpha$ would be the bottom-up choice. Set
$$
\beta=\alpha+e_i,\qquad Z=T-\beta=Y-e_i.
$$
Then $\beta$ is a valid enlarged last strip and **row $i$ can be marked**, because row $j$ is occupied above it.

We must fill $Z$ by $a$ while retaining the exceptional upper tableau. For every $h\ge i$, all capacities below $h$ were used, so
$$
S_h(Y)=S_{h+1}(T)-t>S_{h+1}(b)-t\ge S_h(a).
$$
Consequently the last equality for $(Y,a)$ occurs at $p<i$ or $p=0$. Removing the box in row $i$ preserves weak dominance, and preserves the top $p$ rows. Below $p$, subtracting the common prefix total shows that the lower part of $Z$ dominates the remaining letters, with equal total. Use the fixed filling from (1) there and keep the upper tableau. Append the enlarged strip $\beta$ marked in row $i$.

These outputs have their mark on the last strip, disjoint from all earlier outputs. From $\beta$ and the mark $i$ one recovers $\alpha$, hence $Y,p$ and the retained upper tableau. There was at most one exception for this pair of strip and upper tableau. This proves injectivity and the lemma, with the equality case following from (2).

## Why two starting rows suffice

Return to $T=(m^{k-2},m-y,m-x+1)$. A failure of dominance gives $\chi=0$. In fact $\Delta=K(T-e_k;b)$ by rotation, and $T-e_k$ is a partition that has the same prefix sums through $k-1$. Hence weak dominance holds exactly when $\Delta>0$, so $\Delta=0$ gives a tie. For strict dominance the lemma gives $\chi\le1$. Otherwise $p\le k-1$ because $S_k(T)=|b|+1$. We need only bound the upper factor in (2).

* If $p\le k-2$, its shape is a rectangle of $p$ full rows. Every column has to be $1,\ldots,p$.
* If $p=k-1$, its first $m-y$ columns have height $p$ and are forced in the same way. For $p>1$ each other column has height $p-1$ and omits one letter. The content determines the multiset of omissions. The omitted letters must occur in weakly decreasing order from left to right, since omitting a smaller letter makes the column entrywise weakly greater and strictly greater somewhere. For $p=1$ the upper tableau is a single forced row.

Thus the upper factor is one. Full stationary strips and $x=m$ are allowed throughout, as is $x=y+1$ when the last two target rows have equal length. This proves the claim.

**A three-row obstruction.** Take the [negative control](../checks/branch_order.py) with start $(2,2,1,0)$ in a $4\times3$ rectangle and $b=(2,2,2)$. Its reverse complement is $(3,2,1,1)$ and $p=3$. The upper shape $(3,2,1)$ has two fillings, with rows $(112,23,3)$ and $(113,22,3)$. Indeed both ones must be in row one and the first column is forced, leaving a choice of $2$ or $3$ for the top right box. The lower problem is a single box and no letters, so $\chi=2$. Both tableaux put the final singleton in the bottom row, corresponding to a first-row box at the original start. Thus the first-row count is two while its difference from $\chi$ is zero. The multiplicity of the saturated prefix explains exactly why the proposed bound fails here.

## How Lean treats equality prefixes

The [formal proof](../Gap/Bound.lean) gives the same bound for all strictly dominant shapes. It uses a simultaneous induction instead of splitting a tableau at equality. Here are the details in the original orientation, with rows numbered from zero and the remaining $s$ strips in increasing order.

For a starting shape $z$ define $G_z(r)$ to be the total number of empty boxes in the first $r$ rows. Write $L(t)$ for the sum of the first $\max(0,s-t)$ strip sizes. The [prefix condition](../Gap/Prefix.lean) with cutoff $d$ means
$$
G_z(k-t)\le L(t) \quad\text{whenever }0\le k-t\le d.
$$
For $t>k$ take the empty prefix. There is exactly one more empty box than the sum of the remaining sizes. Thus the condition cannot hold with $d=k$. At $d=k-1$ it is precisely strict dominance of the rotated complement, because the total difference is one.

The first induction statement bounds $\chi$ by the number of ordinary completions after adding a specified available box in row $i$, provided the prefix condition holds through $i$. The second bounds $\chi$ by one when the condition holds through $k-1$. In either statement, [commute the singleton past the first strip](../Gap/Rec.lean). The recurrence sums $\chi$ for ordinary first steps and subtracts the ordinary continuations of each enlarged first step with its excess weight.

Consider an ordinary first step $z\to y$. Row $j$ has remaining capacity if $y_j<z_{j-1}$, with $z_{-1}=m$. When all earlier rows are saturated, the first $r\le j$ gaps in $y$ sum to $G_z(r-1)$ for $r>0$. The new prefix condition through $j$ follows from the old one through $j-1$ and the increasing order of the sizes. A greedy step preserves the entire old cutoff. For a given prefix it either uses all row capacities in that prefix or spends all its boxes there.

* If the first row with capacity occurs by the cutoff and a later row grows, enlarge the strip at that first row. The first induction statement in the smaller problem bounds the contribution by the number of ordinary completions of the enlarged strip. The selected row is never the last occupied row of that enlarged strip. Removing the selected box recovers the predecessor. [Summing](../Gap/Sum.lean) uses at most the excess coefficient.
* Otherwise, if such a row occurs by the cutoff, the strip is greedy. In the second statement this uses the single unit of allowance. In the first, the distinguished box in row $i$ can still be added, and no growth occurs below it. This gives an ordinary step from the initial shape with that box already added.
* When every row through $i$ is saturated, the prefix condition propagates through $i+1$. Hence $i+1<k$ by the area condition. In the first induction statement, move the distinguished box to that row. Interlacing holds from the enlarged initial shape, since the box in row $i$ increased the capacity of row $i+1$ by one. This continuation is recognizable by growth in row $i+1$. For a fixed output, the saved box therefore has a unique possible row in the last two cases. The [corner proof](../Gap/Corner.lean) checks this disjointness. Saturation through $k-1$ is impossible in the second statement.

Both statements start with the empty list. The [application](../Gap/Apply.lean) handles the original two-row shape using the strict prefix bound above the threshold, the earlier uniqueness bound at or below it, and deletion of full strips. The [public theorem](../Gap.lean) supplies the proved bound to this application. Its hypotheses are just the numerical data of the special Schubert problem.
