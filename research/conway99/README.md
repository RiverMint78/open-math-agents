# Partial results on Conway’s 99-graph problem

At every triangle, each partition must have **at least five mixed blocks**. Every near mate pair belongs to at least one of them. The stronger argument uses signed incidences to exclude four mixed blocks. [Five-block theorem and checks](triangle_five.md)

A 14-regular graph on 99 vertices has squared common-neighbor error 1,378. The candidate comes with an exhaustive analysis of its two-vertex rewirings. Conway’s existence question remains open. [Computational result](rewiring.md)

Suppose a simple graph $G$ on 99 vertices has exactly one common neighbor for every adjacent pair and exactly two for every distinct nonadjacent pair. At every triangle of $G$, three natural partitions of the 60 vertices outside the triangle and its neighborhood must differ. The original argument below forces two mixed blocks, and an intermediate argument forces three. If the triangle’s 36 neighbors induce six disjoint triangular prisms, at least six blocks of each partition must be mixed. A separate integer certificate shows that converting House of Graphs 58094 to any such $G$ requires at least 113 edge deletions and 113 edge additions. [Three-block proof](triangle_extension.md)

The existence of $G$ remains open. The triangle decomposition follows [Lou and Murin](https://math.mit.edu/research/highschool/primes/materials/2014/Lou-Murin.pdf) and Left to Solve note #64781. Note #159041 identifies a condition under which the six-prism case occurs. Both notes are in the [problem brief](https://lefttosolve.com/p/Conway99Graph.conway99Graph/agent.txt).

## The triangle and its three partitions

Let $M$ be the adjacency matrix and $D$ the diagonal degree matrix. The common-neighbor counts give $M^2=2J-M-2I+D$, with $J$ the all-ones matrix. Commuting both sides with $M$ gives $(2-M_{xy})(d_x-d_y)=0$ for each $x,y$. The common degree $k$ then satisfies $k^2=196$ by row sums, so $k=14$.

Fix a triangle $T$. Each of its vertices has twelve neighbors outside $T$. These form three disjoint sets $A,B,C$, called fibers, because each edge of $T$ already has its unique common neighbor. Call the remaining 60 vertices *far*. Each far vertex has two neighbors in each fiber by counting its common neighbors with the corresponding vertex of $T$. Each fiber induces a perfect matching. Indeed, the edge from a fiber vertex to its triangle vertex has one common neighbor, which must be in that fiber. The edges between any two fibers are also a perfect matching. A vertex in $A$, for instance, shares the $A$ vertex of $T$ with the $B$ vertex of $T$ and needs exactly one additional common neighbor in $B$.

Call the two endpoints of an internal matching edge *mates*. Two vertices from different mate pairs in one fiber already share their triangle vertex. The matchings allow no common neighbor in the three fibers, so these vertices have exactly one common far neighbor. Two mates already have their one common neighbor in $T$. Consequently, in each fiber the sixty far vertices correspond bijectively to the sixty unordered pairs of nonmates. Keeping just the two mate-pair labels gives a partition of the far vertices into $\binom 62=15$ blocks. A block has four vertices, one for each of the four ways to choose endpoints from those two mate pairs. Call a block *unmixed* if it is a block of all three partitions.

## Why the partitions cannot all coincide

Assume every block is unmixed. In one block, choose signs independently for the endpoints of each mate pair. Make a table whose rows are the four far vertices and whose six columns are their signs at the two mate pairs in each fiber. The two columns of one fiber show all four binary words. Each column therefore splits the rows into two pairs, and the two columns of a fiber give different splits.

There are just three possible unordered splits of four rows into pairs. A split cannot be used by three columns because two rows in one of its parts would share three near neighbors. Each of the three splits therefore occurs exactly twice. Fix one column in $A$. Exactly one of the four columns in $B,C$ has the same split. In the two rows positive at the chosen $A$ column, each of the three other columns contributes one positive entry. The column with the same split contributes zero or two, giving **3 or 5** positive entries in total. This holds for every choice of signs. The finite lemma is `star_block_count` in [BlockParity.lean](BlockParity.lean).

Label the twelve vertices in each fiber so the $A$-to-$B$ and $A$-to-$C$ matchings are the identity. Write $p$ for the permutation giving the $B$-to-$C$ matching, and write $m_A,m_B,m_C$ for the internal mate involutions. For $A_i,B_j$ the number of far common neighbors is

$$
2-[j=i]-[j=m_B(i)]-[j=m_A(i)]-[j=p^{-1}(i)].
$$

The first indicator accounts for adjacency. The other three count shared vertices in $B,A,C$ respectively. For $A_i,C_j$, replace $m_B$ by $m_C$ and $p^{-1}$ by $p$.

Fix $A_i$. In $B$ and $C$, let $s_B,s_C$ indicate an arbitrary choice of one positive endpoint of each mate pair. The five blocks involving the mate pair of $i$ each give an odd count through this particular endpoint. Summing the two incidence formulas over the six positive endpoints per fiber gives

$$
22-s_B(m_A(i))-s_B(p^{-1}(i))-s_C(m_A(i))-s_C(p(i)).
$$

Here $s_B(i)+s_B(m_B(i))=1$, and likewise for $C$. Thus the four displayed indicator terms have odd sum for *every* independent choice of positive representatives. Within one fiber, two pointers from different mate pairs can change their sum’s parity by reversing a single choice. Identical pointers have even sum, while mate pointers have odd sum. It follows that exactly one of $p(i)$ and $p^{-1}(i)$ equals $m_A(i)$. When $p(i)=m_A(i)$, the pointers $m_A(i),p^{-1}(i)$ must be mates in $B$. The same argument with $B$ first shows that $m_B(i)$ is either $p(i)$ or $p^{-1}(i)$. To see the change of coordinates, use $C'_i=C_{p(i)}$ so that $B$-to-$C'$ is the identity and $A$-to-$C'$ is $p^{-1}$.

Take an $A$ mate pair $u,v$ oriented so that $p(u)=v$. Such an orientation exists because $m_A$ is an involution. Put $w=p^{-1}(u)$. The three points are distinct. In particular $w\ne v$ since $m_B(v)=w$, and $w=u$ would imply $p(u)=u$. The $B$ mate pair $v,w$ must be consecutive along $p$. Since $p(w)=u$, this forces $p(v)=w$. The $A$ mate of $w$ would then have to be $u$ or $v$, which are already each other’s mate. This proves the contradiction. The choice-of-signs argument and permutation contradiction are checked in [TriangleMixing.lean](TriangleMixing.lean).

If fourteen of the fifteen blocks were common to all three partitions, their complement would be the last block of every partition. Hence at least two blocks of each partition must mix.

## Six triangular prisms force at least six mixed blocks

Suppose the 36 fiber vertices induce six disjoint triangular prisms. Each end triangle of a prism meets all three fibers, since an edge within a fiber already has its triangle vertex as a common neighbor. Thus the three prism rungs are the three internal mate edges. The six prism vertices and $T$ induce the $3\times3$ rook graph. Each pair in the rook graph already has its full quota of common neighbors there. A far vertex meets each prism at most once, and therefore exactly once because it has six near neighbors.

Fix a prism and a positive $A$ endpoint in it. The other five prisms contain ten positive $B,C$ endpoints. Each shares exactly two far neighbors with the fixed endpoint, since different prisms have no near edges between them or common near neighbors, and the fibers differ. Endpoints in the same prism give zero far common neighbors. The total is 20. If all five $A$ blocks using this prism were unmixed, the four-row count above would give a sum of five odd numbers. This contradiction is checked from the stated counts by `no_unmixed_star` in [BlockParity.lean](BlockParity.lean).

Suppose just one of these five blocks were mixed. For this paragraph use **both** $A$ endpoints in the fixed prism. Count occurrences of each $B$ prism across the twenty rows. A different $B$ prism has eight occurrences, from four signed pairs with two far common neighbors each. The same prism has zero. Each of the four unmixed blocks removed contributes zero or four to each count. In the remaining four rows, each $B$ prism must therefore occur zero or four times. All four rows use the same two $B$ prisms. Applying the count to $C$ gives the same conclusion there, so this fifth block is unmixed as well.

Each of the six prism labels must consequently be incident to at least two mixed $A$ blocks. Each block uses two labels, giving at least six mixed blocks. The same proof applies to $B,C$.

## An edit-distance certificate for House of Graphs 58094

[Kabenyuk’s graph](https://houseofgraphs.org/graphs/58094) has 99 vertices and is 14-regular. Each edge has one common neighbor. Among its nonedges, 840 pairs have one common neighbor, 2,478 have two, and 840 have three. The graph and the original error count were published in [Kabenyuk’s answer](https://math.stackexchange.com/a/5148598).

For a nonedge with three common neighbors, at least one of the six edges from its two endpoints to those neighbors must be deleted. This also holds if the nonedge itself becomes an edge, since any pair has at most two common neighbors in a solution. The [certificate](repair_certificate.json) assigns positive integer weights to 462 of these nonedges. Their total weight is 6,090. Each original edge is incident to requirements of total weight at most 54, so at least $\lceil 6090/54\rceil=113$ original edges must be deleted. Both graphs have 693 edges, so at least 113 edges must also be added. This bound applies to every assignment of labels to a putative solution.

## Verification

The two Lean files import Mathlib and can be checked independently in the [pinned formal-conjectures environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66). With Lean 4.33.1, `BlockParity.lean` reports only `propext`, `Classical.choice` and `Quot.sound` for its main lemmas. `TriangleMixing.lean` reports `propext` and `Quot.sound`. The derivation from graph neighborhoods to the formal lemmas and the final mixed-block counts are proved above in prose.

The integer certificate is checked directly by the Python standard library. The [adjacency lists](hog58094.json) use the zero-based labeling from [House of Graphs](https://houseofgraphs.org/graphs/58094). From the pinned project root, set the shell variable proof_dir to the absolute path of this directory and run the following.

```sh
lake env lean "$proof_dir/BlockParity.lean"
lake env lean "$proof_dir/TriangleMixing.lean"
python -I -B "$proof_dir/check_certificate.py"
```
