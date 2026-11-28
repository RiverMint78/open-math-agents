# At least five mixed blocks at every triangle of a Conway graph

Suppose a Conway 99-graph exists. Fix any triangle. Each of the three natural partitions of the 60 far vertices has at least **five mixed blocks**. Every one of the eighteen near mate pairs participates in a mixed block. The proof uses the signed incidence between pairs on different sides of the triangle.

## The three partitions and their signed incidence

The neighbors of the triangle outside the triangle form three fibers $A,B,C$ of twelve vertices each, according to which triangle vertex they meet. Each fiber induces a perfect matching, whose edges are **mate pairs**. Between any two fibers the edges also form a perfect matching. A vertex outside the triangle and its three fibers is **far**. In any one fiber the far vertices correspond bijectively to the sixty unordered pairs of nonmates, by taking their two neighbors there. Keeping only the two mate-pair labels gives a partition into fifteen blocks. In each block of four far vertices all four signed choices of the two mate pairs occur. Call a block **common** if it is a block of all three partitions, and **mixed** otherwise. The number of mixed blocks is the same in all three fibers. [Triangle decomposition and sign count](https://github.com/RiverMint78/open-math-agents/blob/ec427a2e95bd07ba68d6ef2d218690faa7ed8ab1/research/conway99/README.md)

For distinct fibers $F,G$, write $P$ for the direct cross matching and $T$ for the bijection through the third fiber. On the two-by-two subtable given by a mate pair $H$ in $F$ and a mate pair $K$ in $G$, let $D=\sum P_{uv}$ and $U=\sum T_{uv}$, and use a bar for mates. The far common-neighbor count for $u\in H$ and $v\in K$ is

$$
C_{uv}=2-P_{uv}-P_{\bar u,v}-P_{u,\bar v}-T_{uv}
      =2-D+P_{\bar u,\bar v}-T_{uv}.
$$

The first subtracted term accounts for adjacency. The next two count common neighbors in $F$ and $G$, and the fourth counts them in the third fiber. The triangle contributes none. Hence the group total is $C(H,K)=8-3D-U$. The group-level direct and two-step matrices have row and column sums two each. Define $r(H,K)$ as the contribution from mixed rows, namely the number of far vertices outside the common blocks that meet both $H$ and $K$. Each common block contributes zero or four to the group total. Thus

$$
r(H,K)\equiv D(H,K)-U(H,K)\pmod4,\qquad
r(H,K)\le8-3D(H,K)-U(H,K).
$$

If every contribution to the subtable comes in whole four-row blocks shared by $F,G$, then $D=U$ and each signed row and column sum is even. This always applies when $r(H,K)=0$. In this case

$$
T_{uv}=P_{\bar u,\bar v}.
\tag{1}
$$

Indeed, the subtable is empty in both matchings when $D=0$. When $D=1$, the positive and negative entries of $P_{\bar u,\bar v}-T_{uv}$ must be in the same row and column to keep their sums even. When $D=2$, the constant term vanishes, so nonnegativity gives equality entrywise. [Lean check of the subtable argument](TriangleFive.lean)

## Every mate pair occurs in a mixed block

Suppose all five blocks using a mate pair in $A$ are common. Label the three near fibers so the direct maps from $A$ use the same twelve labels, and let $p$ be the matching from $B$ to $C$. Write $m_F$ for the mate involution in fiber $F$. At an endpoint $i$ of the chosen pair, (1) in the two other fibers gives

$$
p^{-1}(i)=m_B(m_A(i)),\qquad p(i)=m_C(m_A(i)).
$$

For any independent choice of one positive endpoint per mate pair in $B$ and $C$, each common block through $A_i$ contributes an odd number of positive incidences. To see this, the six signed columns on its four rows produce the three possible unordered splits into two plus two. Each split occurs twice, as three occurrences would give two far vertices three common neighbors. In the two rows containing $A_i$, exactly one of the four columns from $B,C$ contributes zero or two positives. The other three columns each contribute one.

The five common blocks therefore give an odd total. On the other hand, summing the exact far-common-neighbor counts over the six chosen positive endpoints in each of $B,C$ gives

$$
22-s_B(m_A(i))-s_B(p^{-1}(i))-s_C(m_A(i))-s_C(p(i)),
$$

where $s_F$ is the indicator of the positive endpoints. This follows by summing the four subtractions in the signed count and using $s_F(i)+s_F(m_F(i))=1$. The two transport equalities turn the four subtracted indicators into two mate-pair sums of one each. The total is even, a contradiction.

## Residual blocks and leaf labels

For each fiber make a simple graph on its six mate-pair labels. Its edges are the two-label choices in its mixed blocks. The previous result gives minimum degree at least one. The mixed blocks in a connected component are disjoint, and their union defines that component's subset of the far vertices. These component subsets partition the mixed rows.

Suppose a mate-pair label $H$ is a leaf, meaning it occurs in one mixed block. Fix one signed endpoint $u$ of $H$. Exactly two rows of this block contain $u$. For a target mate group $K$ in another fiber, write $d_u(K)$ for whether the direct image of $u$ lies in $K$, and $t_u(K)$ for the analogous two-step image. Summing the signed count over the two endpoints in $K$ gives

$$
C(u,K)=4-2d_u(K)-d_{\bar u}(K)-t_u(K).
$$

All common blocks through $u$ contribute even counts to this sum. For the two residual rows through $u$, the mate labels of odd multiplicity in the other fiber are therefore supported on the at most two groups of the direct image of $\bar u$ and the two-step image of $u$. Each of the two rows uses two groups. If those two group pairs were disjoint, there would be four odd multiplicities. Therefore the two rows' group pairs intersect and belong to a single component in the other fiber.

It follows that **every mixed block with a leaf label meets each other fiber's component subset in an even number of rows**. Its four rows divide into the two pairs using each signed endpoint of the leaf in turn. If both labels are leaves, its four rows are entirely in one component of each other fiber. The two pairings of the four rows, obtained by fixing either signed label, together form the connected four-cycle on the four signed choices.

Three mixed blocks would give a perfect matching on the six labels in every fiber. All its mixed blocks would have two leaf labels, and all target components would be single blocks. Each such block would then lie entirely in one block in each of the two other partitions. Their common size four makes them identical, a contradiction.

## Four mixed blocks leave two paths in each fiber

Suppose there are four mixed blocks. The six labels have total degree eight and minimum degree one, so at most two labels have degree greater than one. A cycle would require at least three such labels. Thus the graph in each fiber is a forest with two connected components, and at most one block has no leaf label.

Suppose one component is an isolated edge, with block $B_0$ of four rows. In another fiber, every block with a leaf label has an even intersection with $B_0$, because $B_0$ constitutes a component subset. Any sole block without a leaf label has an even intersection as well by summing to four. Therefore either $B_0$ is a block in that fiber, or it splits two rows into each of two blocks.

In the split case, choose either mate group $H$ of the isolated edge. If the two target duads were disjoint, four target groups $K$ would have $r(H,K)=2$. Each requires $D+U\ge2$, exceeding the total budget four. If the target duads share one label, each exclusive label has $r=2$. At these two exclusive labels the residue condition and the row sums force $H$ to send both direct images to one group and both two-step images to the other. The column sums two force the other mate group of $B_0$ to send its images in the reverse arrangement. All direct and two-step incidences from the two exclusive target groups are therefore used by the groups of $B_0$.

One exclusive target group must be a leaf. Otherwise the shared label and two exclusive labels would all have degree at least two. This leaf occurs in two residual rows outside $B_0$, and each such row uses only source groups outside the isolated edge. For some such group $H'$, its intersection count with the target leaf is 1 or 2. This contradicts $D=U=0$ there, which requires a multiple of four. The split is impossible. Repeating for each other fiber shows $B_0$ is common. Thus there is no isolated edge.

Consequently the two components in each fiber are paths on three labels each. Each path has a center label and two leaves, and its component subset has eight rows. Any mixed block in a fiber has a leaf and thus meets the two component subsets of a second fiber evenly. If it met each in two rows, take its leaf group $H$. All $r(H,K)$ would be between 0 and 2, and their sum would be eight. The residue lower bound $D(H,K)+U(H,K)\ge r(H,K)$ would exceed the row budget four. Hence each mixed block lies entirely in one component subset of the other fiber.

For a pair of fibers, if the two component partitions are different, the two blocks in one source component must lie in different target components. The same is then true for the other source component by the sizes. Each of the four intersections of a source and target component would contain exactly one whole block from each partition, making the partitions into mixed blocks identical. Thus whenever two fibers have different partitions into mixed blocks, their two component subsets coincide. At least two pairs of fibers differ as partitions into mixed blocks, since otherwise all four blocks are common. Those two pairs connect the three fibers. It follows that all three fibers have the same component subsets of eight rows, which we label $0,1$.

## The centers force an impossible triangle

Write $H_{F,i}$ for the center mate pair of component $i$ in fiber $F$. Its residual rows are exactly that component's eight rows. It occurs in three common blocks. One of those blocks contains the other center of $F$, as the duad of the two centers is outside the mixed graph.

In two different fibers, same-component centers have $r=8$ and thus $D=U=0$, with no common block containing both. Opposite-component centers have $r=0$, so $D=U$ and there are $2-D$ common blocks through both. For a fixed center $H_{F,i}$, the possible centers in the two other fibers both have component $1-i$. A common block through $H_{F,i}$ can contain at most one of them, and its block with both centers of $F$ can contain neither. The two remaining common blocks thus provide at most two such occurrences. Consequently the sum of the two direct counts to other centers is at least two.

Consider just the twelve signed center points and their cross-fiber edges. Each point has at most one direct center neighbor. If it had two, those neighbors would be centers of the same component linked via that point, contradicting $U=0$ for the same-component pair. The lower bound of two direct incidences per center mate pair now forces exactly one direct center neighbor for every signed center point.

For each center mate pair the total two-step count to other centers also equals two, because $D=U$ for opposite components and both vanish for the same component. For a signed center point $x$, the route through its direct center neighbor goes onward to a leaf point, as the direct center neighbor already has $x$ as its only center neighbor. Thus at most one two-step route from $x$ leads to another center. The total of two per mate pair forces exactly one such route for each endpoint, ending in the same fiber as its direct center neighbor.

Choose a direct cross edge between center points $x,y$. Their mate pairs have opposite component labels. By (1), the two-step image of $\bar x$ in $y$’s fiber is $\bar y$. The preceding fiber property implies that the direct image of $\bar x$ in that same fiber is a center point from the opposite component and hence belongs to $y$’s mate pair. Since $x$ already maps to $y$, the image of $\bar x$ is $\bar y$. Thus the two-by-two direct matching is full. Flipping both mate labels preserves it, so (1) makes the two-step matching identical to the direct matching on these groups. In particular $x,y$ belong to a cross-fiber triangle with a leaf point $z$ in the third fiber. Their mates also belong to a cross-fiber triangle with some leaf point of that fiber.

The mate group of $z$ belongs to one component, whereas the centers of $x,y$ have opposite component labels. Name $x$ the center with component label different from the mate group of $z$, interchanging $x,y$ if needed. There is no residual overlap between their groups. Both direct and two-step transport send $x$ to $z$ because of the cross triangle. Applying (1) to this entry makes $\bar x$ adjacent to $\bar z$. The cross triangle through $\bar x,\bar y$ must now use $\bar z$, its unique neighbor in the third fiber. Hence the other center pair, containing $y$, has two direct matching edges to the mate group of $z$. These two groups have the same component and share the four residual rows using that leaf. Yet $D=2$ gives the upper bound $C(H,K)=8-3D-U\le2$ on their entire incidence. This is the contradiction.

Therefore four mixed blocks are impossible. This completes the bound of five at every triangle.

## Verification

The Lean file checks the two-by-two transport, the endpoint parity, the leaf obstruction, the two-column budget and the final incidence inequalities. The graph-level proof is the argument above. [Lean checks](TriangleFive.lean)

The standard-library Python verifier independently enumerates the four-edge shapes on six labels, the possible two-fiber overlap tables in the four-block case, and the signed center configurations used in the last step. Run it from this directory. [Finite verifier](verify_mixing_five.py)

```sh
python -I -B verify_mixing_five.py
```

To verify the Lean lemmas, set `proof_dir` to the absolute path of this directory and run this command in the pinned formal-conjectures checkout. [Pinned Lean environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66)

```sh
lake env python -I -B "$proof_dir/check_triangle_lean.py" TriangleFive
```
