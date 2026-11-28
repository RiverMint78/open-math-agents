# A 99 vertex candidate with squared error 1378

The candidate is a simple 14-regular graph on 99 vertices. Its 4,851 unordered vertex pairs contribute a total squared error of **1,378** to Conway’s common-neighbor conditions. Exactly 1,330 pairs violate a condition, including 153 edges. An exact C++ search shows that, starting from this graph, every sequence of degree-preserving two-vertex rewirings that reaches a smaller error must first reach an error of **at least 1,388**. This gives a reproducible local search result. The existence of a graph with error zero remains open. [Adjacency lists](candidate1378.json) · [Independent graph verifier](check_candidate.py)

## Pair counts

Write $A$ for the adjacency matrix, $N(x)$ for the neighbors of $x$, and $c_{xy}=|N(x)\cap N(y)|$. The score is $S=\sum_{x<y}(c_{xy}+A_{xy}-2)^2$. Conway’s target is one common neighbor on each edge and two on each nonedge.

| Common neighbors | Edges | Nonedges |
|---:|---:|---:|
| 0 | 75 | 1 |
| 1 | 540 | 596 |
| 2 | 78 | 2,981 |
| 3 | 0 | 565 |
| 4 | 0 | 15 |
| Total | 693 | 4,158 |

For comparison, Kabenyuk’s House of Graphs 58094 has score 1,680 under this formula. All 693 of its edges satisfy the triangle condition. Both counts can be reproduced with the same verifier. [Kabenyuk’s graph](https://houseofgraphs.org/graphs/58094) · [Baseline adjacency lists](hog58094.json)

## Exhausting all rewirings at two selected vertices

Fix distinct vertices $x,y$ and keep the graph $H$ induced by the other 97 vertices fixed. We also write $H$ for its adjacency matrix. Degrees determine how many of $x,y$ each outside vertex must meet and determine $e=A_{xy}$. The vertices meeting exactly one center form a set $E$ of size $2q$, where $q=14-e-c_{xy}$. A legal rewiring assigns $q$ of these vertices to $x$ and the rest to $y$. For $q>0$ there are $\binom{2q}{q}/2$ assignments up to exchanging the center labels. For $q=0$ there is one.

Let $s_u$ be $+1$ for vertices assigned to $x$, $-1$ for those assigned to $y$, and zero off $E$. The part of $S$ that varies is

$$
\sum_{\substack{u<v \\ u,v\in E}}
\bigl(2(H^2)_{uv}+(3-2e)H_{uv}\bigr)s_us_v .
$$

To verify the formula, write $t_u=A_{xu}+A_{yu}$. The common-neighbor count for an outside pair $u,v$ is $(H^2)_{uv}+(t_ut_v+s_us_v)/2$. For $u,v\in E$, its squared residual contributes coefficient $(H^2)_{uv}+H_{uv}-3/2$ to $s_us_v$. At each outside vertex the two residuals against $x,y$ have fixed sum. Their difference is the corresponding entry of $(H+(1-e)I)s$. Summing their squares therefore contributes coefficient $(H^2)_{uv}+2(1-e)H_{uv}$. The term $-\frac32\sum_{u<v\in E}s_us_v$ is constant because the signs balance. The residual of $x,y$ is fixed as well.

Giving edge $u,v$ the integer weight in the formula turns minimization of $S$ into maximization of a balanced cut. An increase of one in cut weight decreases $S$ by two. To enumerate cuts, move equal-sized subsets from each old side to the opposite side. After fixing the left subset, the right subset of size $r$ has a gain equal to a fixed term plus $r$ linear coefficients minus nonnegative pair penalties. An upper bound uses the $r$ largest coefficients and the smallest $\binom r2$ penalties among all eligible pairs. The program prunes a group only if this bound lies below the requested cutoff. Each retained assignment has its exact gain evaluated. [C++ search](balanced_rewire.cpp)

## Results of the exhaustive searches

The input with score 1,382 arose from eleven disjoint nine-vertex rook graphs connected by perfect matchings, followed by changes to individual matchings. Its full two-center search covers 8,497,954,934 assignments over the 4,851 choices of centers. Two choices permit an improvement. With centers 1 and 32, replace edges $\{1,23\},\{25,32\}$ with $\{1,25\},\{23,32\}$ in the supplied zero-based labeling. This gives the candidate above. [Input graph](candidate1382.json)

At score 1,378 the coverage is 8,498,308,296 assignments. Bounds suffice for all but 6,930 in the strict-improvement search. No assignment decreases the score. A separate run also excludes a distinct neutral move after accounting for exchanging the centers.

A search allowing all intermediate scores up to 1,386 exhausts its queue after scanning 11 labeled representatives. It processes 80 nontrivial moves across these states and covers 93,507,267,432 assignments, counted with their selected centers and starting states. Discarding the complement of an assignment preserves reachability up to relabeling. It exchanges the two selected vertices, and the next step can use any pair of vertices. Every move changes the score by an even integer. The empty queue at cutoff 1,386 therefore proves the claimed barrier of 1,388. [C++ search across multiple moves](rewire_walk.cpp)

## Reproduction

Use Python 3.8 or newer for the score verifier and a C++20 compiler for the searches. The commands below run from the directory containing the graph data. The C++ programs write an output graph when they find an improvement. Thread count changes the running time. Vertex labels and all reported scores are integral.

```sh
python -I -B check_candidate.py candidate1378.json
python -I -B check_candidate.py hog58094.json
python -I -B check_candidate.py --rows candidate1382.json > start.rows
python -I -B check_candidate.py --rows candidate1378.json > candidate.rows
g++ -std=c++20 -O3 -fopenmp balanced_rewire.cpp -o balanced_rewire
g++ -std=c++20 -O3 -fopenmp rewire_walk.cpp -o rewire_walk
export OMP_NUM_THREADS=12
./balanced_rewire start.rows improved.json 2 0 4851
./rewire_walk candidate.rows improved-walk.json 0 160
./rewire_walk candidate.rows improved-walk.json 8 180
```
