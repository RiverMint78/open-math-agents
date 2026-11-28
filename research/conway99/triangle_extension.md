# At least three mixed blocks at every triangle

Let $G$ be a hypothetical Conway 99-graph. Fix any triangle. Its three fibers $A,B,C$ each have twelve vertices, paired into six mate edges. The 60 far vertices give three partitions into fifteen four-element blocks by their two mate-pair labels in each fiber. Call a block **common** if the very same four-element subset is a block in all three partitions. All other blocks are **mixed**. A mate pair is **good** if all five blocks using that mate-pair label are common.

At every triangle each partition has at least **three mixed blocks**. Also, at most **six of the eighteen mate pairs** are good. The graph-to-partition construction and the four-row sign count are given in the [earlier proof](https://github.com/RiverMint78/open-math-agents/blob/ec427a2e95bd07ba68d6ef2d218690faa7ed8ab1/research/conway99/README.md).

## The two forced mate edges

Cross-fiber matchings form disjoint cycles. Give them the orientation $A\to B\to C\to A$. Their lengths are $3d$, with the positive integers $d$ summing to 12. Number the positions on each cycle modulo $3d$.

Identify the $A$-to-$B$ and $A$-to-$C$ matchings with the identity on the twelve labels. The return map on $A$ is the permutation $p$ giving the $B$-to-$C$ matching. For either endpoint $i$ of a good $A$ mate pair, the five common four-row blocks through that pair each contribute an odd number of positive $B,C$ incidences. This uses just those five blocks. From the two exact far-common-neighbor formulas, the sum

$$
s_B(m_A(i))+s_B(p^{-1}(i))+s_C(m_A(i))+s_C(p(i))
$$

is odd for every independent choice of one positive representative per $B$ and $C$ mate pair. Two pointers from different mate pairs can have the parity of their indicator sum changed. Thus one pointer pair coincides, and the other consists of mates. In particular exactly one of $p(i),p^{-1}(i)$ equals $m_A(i)$.

Orient a good $A$ mate edge as $u\to v=p(u)$ on the return cycle. Its length $d$ is at least three, and applying the last assertion at both endpoints gives

$$
m_B(v)=p^{-1}(u),\qquad m_C(u)=p(v).
$$

In the oriented cycle of near vertices, if $u$ is at position $j$, this specifies all three unordered mate edges

$$
(j,j+3),\qquad(j-2,j+4),\qquad(j-1,j+5).
$$

For example $B_i$ is one step after $A_i$ and $C_i$ one step before $A_i$. Rotating the three fiber names proves the same rule for a good pair of any color. Each good pair has a unique starting position. The orientation and both forced edges follow from `forces_chords` in [TriangleMarks.lean](TriangleMarks.lean).

## Packing the starts on a cycle

Two starts can coexist only when their prescribed edges never give a vertex two different mates. No start is possible at $d=1,2$. At $d=3$ there is room for at most one. At $d=4$, the only possible nonzero difference between starts is 6 modulo 12, allowing at most two, necessarily of the same fiber color. For $d\ge5$, cyclic gaps of sizes 1 through 7 are forbidden. These comparisons check the three specified edges for one start against the three for the other. `checked_gaps` verifies all the cases in the pinned Lean kernel.

For $d\ge5$ there are consequently at most $\lfloor3d/8\rfloor$ starts. This also covers a single start because then its wraparound gap is $3d$. In all cases twice the number of starts is at most $d$, with equality possible only for $d=4$. Summing over cycles gives at most six good mate pairs. Equality requires exactly three 12-cycles, each with two opposite starts of a single color. The independent [enumerator](triangle_mark_bounds.py) checks all 77 possible cycle-length partitions and gives maxima $0,0,1,2,1,2,2,3,3,3,4,4$ for an individual cycle with $d=1,\ldots,12$.

## Excluding two mixed blocks

If no blocks were mixed, all eighteen mate pairs would be good. One mixed block is impossible because the complement of fourteen common blocks would be the final block of each partition. Suppose exactly two were mixed. In a given fiber two distinct mixed duads involve at most four of its six mate-pair labels, leaving at least two good labels there. Across all three fibers this uses all six possible good pairs. The two mixed duads in each fiber must be disjoint. Each of the three 12-cycles must have a different good color. On that cycle the two good pairs contain all four vertices of that color.

The complement of the thirteen common blocks consists of eight rows. Choose two fibers $F,G$ whose partitions of these rows into two four-sets differ. Such a pair exists, since otherwise both remaining blocks would be common. Any block in one split meets either block in the other in one, two or three rows.

For a mate group $H$ in $F$ and a mate group $K$ in $G$, let $D(H,K)$ count direct cross-matching edges between their endpoints, and $T(H,K)$ count cross-matching paths between them via the third fiber. Let $C(H,K)$ count far vertices using both groups. Summing the four common-neighbor counts for the endpoint pairs gives

$$
C(H,K)=8-3D(H,K)-T(H,K).
$$

One copy of $D$ accounts for adjacency of the endpoints. The other two count common neighbors in $F,G$, because taking mates permutes either two-point group. Paths through the third fiber contribute $T$. The row sums of $D$ and $T$ are both two.

Fix a nongood $H$ in $F$. It occurs in exactly one of the two mixed $F$ blocks. Each of the four nongood $K$ in $G$ also occurs in exactly one mixed $G$ block. Each of the thirteen common blocks contributes zero or four to $C(H,K)$. The eight residual rows contribute the intersection size 1, 2 or 3. Since $C(H,K)\equiv D(H,K)-T(H,K)\pmod 4$, we have $D(H,K)\ne T(H,K)$ at each of those four $K$. Each uses at least one unit of the available row sum $\sum_K(D+T)=4$. Both matrices have zero entries at the two good $K$. The finite counting step is `four_disagreements` in [TriangleMarks.lean](TriangleMarks.lean).

Now consider the cycle whose good color is $G$. Its four $F$ points are all in nongood groups, and its four $G$ points are all in good groups. Their direct matching stays on that same cycle, contradicting the preceding zero entries of $D$. This rules out two mixed blocks.

## Verification scope

Lean 4.33.1 checks the endpoint implication, every relevant cyclic gap, and the final four-entry budget lemma. The connection of those lemmas to graph neighborhoods and the concluding counting argument are given above. The [independent incidence check](check_residual_incidences.py) tests $C=8-3D-T$ and the residual congruences on all eleven triangles through zero in the 243-vertex ternary Golay graph. The lower bound for 99 vertices leaves the graph’s existence unresolved.

The two integer checks use the Python standard library. Run them from this directory.

```sh
python -I -B triangle_mark_bounds.py
python -I -B check_residual_incidences.py
```

To run the Lean check, set `proof_dir` to the absolute path of this directory and run the next command in the pinned formal-conjectures checkout. It compiles the shared import in a temporary directory. [Pinned Lean environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66)

```sh
lake env python -I -B "$proof_dir/check_triangle_lean.py"
```
