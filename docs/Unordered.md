# What if one forgets the order of the distances?

**Result.** For the full wreath signatures in [the classification](Full.md), even the unordered multiset of valencies determines the action up to a single kind of ambiguity. The ambiguity can occur at several levels independently. One may replace the symmetric group on pairs of four letters by the group of all permutations preserving three unordered pairs of points, or vice versa. Their orders are 24 and 48.

[Algorithm, §4](Algorithm.md) proves that the **ordered** counts always determine the action. The [Lean proof](RecoveryLean.md) also classifies coincidences of the full unordered pair partition and counts the alternatives. [Unordered recovery in Lean](UnorderedLean.md) now proves the implication from just the multiset of valencies. It gives an executable decoder and resolves each ambiguity using the exponent of two in the permutation image order. The number-theoretic argument below is a written proof. It only needs the list of possible full wreath actions. It applies to such permutation groups independently of their geometric realization.

## Two equivalent observations

Up to relabeling of the points, the partition of ordered pairs into orbits, with the names of the orbits forgotten, carries exactly the same information here as the unordered multiset of valencies. Indeed that partition gives the list of counts from one point, by transitivity. Conversely the only substitution allowed by the lemma below preserves the partition. For the six pairs of letters in a four-letter set, partition them into complementary pairs. The off-diagonal orbitals are the complementary pairs and the remaining pairs of distinct points. These are exactly the orbitals for the other action as well. In a full wreath action, a pair is classified by its first difference and the orbital there, so this identification extends inside any larger list.

The [two six-point examples](Algorithm.md) have the same off-diagonal intersection dimensions as a set, as well as the same unordered counts. Retaining *which* orbital has the greater intersection dimension removes the ambiguity. Recovering the exact subgroup on a given point set is a different question. For that [the triple rank theorem](RankTable.md) applies.

## Classification of unordered coincidences

**Claim.** Two full wreath signatures have the same multiset of valencies if and only if they become identical after replacing every $(4,2)$ by $(2,1),(3,1)$ in inner-first order.

Write
$$
 L_{a,b}(u)=\binom au\binom bu,\qquad 1\le u\le a\le b,
$$
for a local block with level $(a+b,a)$. Its entries sum to $\binom{a+b}a-1$. Thus after sorting the *whole* list by size the blocks still occur in their inner-first order, with each block sorted internally. Every local entry is strictly smaller than the next scale. Two first blocks of the same length must have the same degree by taking their sum, hence the same parameters.

Suppose the longer first block has parameters $a,b$ with $a\ge2$ and the shorter $p,q$ with $p<a$. Each is normalized to scale one. Set $v$ equal to the common first entry. The shorter block has to be exactly a sorted prefix of the longer, and its degree divides all remaining entries. The local sequence is strictly log-concave by the ratio
$$
 \frac{L_{a,b}(u+1)}{L_{a,b}(u)}
   =\frac{(a-u)(b-u)}{(u+1)^2}.
$$
In particular minima on any interval occur at its ends. With $d=b-a$ the minimum is $\binom ba$ for $d=0,1,2$ and $ab$ for $d\ge3$. This follows by testing $d=2,3$ and using monotonicity of $\binom ba/b$ in $b$. Equality of the end entries for $a\ge2$ occurs only at $(a,b)=(2,5)$, giving two tens. For $d=0,1,2$ the second sorted entry is $ab$, since $L_{a,b}(a-1)=a\binom b{a-1}\ge ab$.

### Case $d=0$

Here $v=1$. If $p\ge2$, then $q=p$ and the second entries $p^2,a^2$ differ. Otherwise $p=q=1$ and the first degree is two. For $a\ge3$ the remainder after division would begin with $a^2/2$ twice, coming from the two endpoints of the interval $1,\ldots,a-1$. Repetition of the minimum forces the two tens just described, impossible for integral $a$. For $a=2$ division leaves the next minimum equal to two. The only possible first block with minimum two is the single entry from $(3,1)$ in level notation. Both decompositions have now consumed degree six and two entries. This is exactly the claimed replacement.

### Case $d=1$

Here $v=a+1$ and the second entry is $a(a+1)$. A first block of length one would require $a+2$ to divide $a(a+1)$, impossible by reduction modulo $a+2$. For $p\ge2$ and $q-p\le2$, its second entry $pq\le(a-1)(a+1)$ is too small. For $q-p\ge3$ we have $pq=v$ and its second sorted entry is at most $\binom p2\binom q2<v^2/4$, also too small.

### Case $d=2$

Now $v=(a+1)(a+2)/2$ and $w=a(a+2)$ is the second entry. We have $v+1<w<2(v+1)$, excluding $p=1$. If $q-p\le2$, the shorter minimum is at most $(p+1)(p+2)/2<v$. Otherwise $pq=v$, and its second entry satisfies
$$
 \frac wv=\min\left(\frac{(p-1)(q-1)}4,\frac{\binom{q-1}{p-1}}{p^2}\right)<2 .
$$
This forces $2\le p\le8$ and $p+3\le q\le p+6$. Indeed for $p\ge9$ the second expression is at least $(p+1)(p+2)/(6p)\ge2$, and the first also exceeds two. For $q\ge p+7$ both are at least two, using $\binom{p+6}7\ge2p^2$ for $p\ge2$ (equality at two and increasing ratio to $p^2$).

For transparency the 28 products in this range with $pq=\binom{a+2}2$ and $a>p$ leave the following triples $(p,q,a)$
$$
 (2,5,3),(3,7,5),(4,7,6),(4,9,7),
 (5,9,8),(5,11,9),(6,11,10),(7,13,12).
$$
Only $(3,7,5)$ has the same second entry. Its shorter block contains 63, absent from the longer sorted block $21,35,175,210,350$.

### Case $d\ge3$

We have $v=ab$. Put $C=\binom a2\binom b2$. The case $p=1$ is excluded because $1+v$ cannot divide $C$, by the coprimality calculation of [Algorithm, §4](Algorithm.md). Hence $a\ge3$. Since $pq\ge v>p(p+3)$, we have $q>p+3$, so $pq=v$. The shorter entry $C'=\binom p2\binom q2$ satisfies
$$
 \tfrac12 C<C'<C,\qquad C'>v.
$$
Indeed $p+q>a+b$ and $p+q\le2+v/2$, and $4C'/v=v-p-q+1$ with $v\ge18$. The entries numbered $2$ through $a-1$ in the original, unsorted longer block are at least $C$. At $a-1$ the ratio to $C$ is at least its value $a(a+1)/(6(a-1))\ge1$ at $b=a+3$, and log-concavity covers all the intermediate entries. Consequently $\binom ba=C'$.

Here are small explicit bounds ruling this out. Define
$$
 R_d(a)=\frac{\binom ba}{C}=
 \frac{4\binom{a+d-2}d}{a^2(a-1)^2},
 \qquad T=\frac{4\binom ba}{ab}.
$$
It is necessary that $1/2<R_d(a)<1$, that $T$ be integral and that $p+q=v+1-T$. The ratio increases in $d$ and
$$
 \frac{R_d(a+1)}{R_d(a)}=\frac{(a+d-1)(a-1)}{(a+1)^2}.
$$
For $d=3$ the ratio $R_3(a)$ is at most $4/9$, and for $d\ge8$ it is at least $R_8(3)=1$. For $d=4$ only $a=3$ can occur. For $d=6$ only $3\le a\le6$ can occur and for $d=7$ only $a=3$. For $d=5$ integrality of $T=(a+1)(a+2)(a+3)(a+4)/(30a)$ implies $a\mid24$.

| $d$ | Remaining $a$ before testing $T$ | Corresponding $T$ |
|---:|---|---|
| 4 | 3 | $20/3$ |
| 5 | 3, 4, 6, 8, 12, 24 | $28/3,14,28,99/2,364/3,1365/2$ |
| 6 | 3, 4, 5, 6 | $112/9,21,168/5,154/3$ |
| 7 | 3 | $16$ |

The two integers in the $d=5$ row require sums $23,39$, above the bounds $2+v/2=20,35$. The other two require discriminants $240,105$, neither square. This excludes every case.

This proves the claim by induction on the remaining length. The converse follows from the matching degree and local multiset $\{1,4\}$.

## The multiset and the group order together suffice

 In the expanded list replace each disjoint occurrence of $(2,1),(3,1)$ by a single placeholder of degree six. All lists giving the same multiset arise by choosing either form at each placeholder. For a sequence of local actions of degrees $m_i$ and orders $o_i$ in inner-first order the group order is
$$
 |G|=\prod_i o_i^{\prod_{h>i}m_h}.
$$
This follows by adjoining each new outer level to the inner group $P$ and using $|P\wr G_i|=|P|^{m_i}o_i$. The two choices at a placeholder have local orders $4!=24$ and $(2!)^3 3!=48$. Both give degree six, so every exponent at every other position is unchanged. Enumerate placeholders from the outside as $1,\ldots,t$ and let $e_s$ be the product of the degrees strictly outside the $s$-th. Then $e_{s+1}\ge6e_s$. With $B$ the order obtained using only the single levels at placeholders, the actual order is
$$
 |G|=B\,2^{\sum_{s=1}^t \epsilon_s e_s},
$$
where $\epsilon_s=1$ for a two-level choice and zero otherwise. If two choices differ last at index $r$, then the difference of their sums has absolute value at least $e_r-\sum_{s<r}e_s>0$, since $\sum_{s<r}e_s<e_r/5$. Thus the order uniquely determines every bit, recoverable by subtracting the largest possible weights first.
