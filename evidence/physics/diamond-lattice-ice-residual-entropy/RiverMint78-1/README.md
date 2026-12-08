# A lower bound for the cubic-ice configuration constant

The configuration constant per oxygen vertex satisfies
\[
1.5054624302\ \le w\ \le 1.527699.
\]
The lower endpoint improves the published bound \(1.5053744189\ldots\). The upper endpoint is the established cubic-ice bound from the problem brief, rounded upward. This certifies an enclosure of the configuration constant \(w\), whose logarithm gives the entropy per molecule in units of \(k_B\). [Problem and verification contract](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy) · [Chen and Ran, Sections 4.2 and 11](https://arxiv.org/abs/2608.07613)

## Pairing one sublattice

Write the diamond lattice as two copies \(A\) and \(B\) of \(\mathbb Z^3\). The neighbors of \(A_x\) are \(B_x\) and \(B_{x+e_i}\) for the three coordinate vectors \(e_i\). For example, take the four tetrahedral displacements \(d_0=(1,1,1)\), \(d_1=(1,-1,-1)\), \(d_2=(-1,1,-1)\), \(d_3=(-1,-1,1)\). The three vectors \(d_i-d_0\) give the primitive coordinates on each sublattice and the second sublattice is offset by \(d_0\). Work with the periodic quotient \(G_L\) obtained by reducing the primitive coordinates modulo \(L\). It has \(N=2L^3\) vertices. We use \(L>34\), so every closed path of length at most 34 lifts to a closed path in the infinite lattice. These quotients tend to the configuration constant in the problem.

At every vertex in \(A\), independently choose one of the three pairings of its four incident edges uniformly. Replace each paired two-edge path by an edge between its two endpoints in \(B\). Call the resulting 4-regular graph \(H\), retaining the identity of each new edge as its two-edge path. If \(E\) counts Eulerian orientations, then
\[
E(G_L)=(3/2)^{|A|}\,\mathbb E[E(H)].
\]
Indeed, each Eulerian orientation of \(G_L\) is compatible with exactly two pairings at each vertex of \(A\), since each edge entering that vertex must match an edge leaving it. For a fixed pairing choice, each Eulerian orientation of \(H\) expands uniquely to a compatible orientation of \(G_L\). Summing over the \(3^{|A|}\) pairing choices proves the identity.

Write \(\ell(H)=\sum_C 3^{-|C|}\), where \(C\) runs over simple unoriented cycles with edges distinguished. Theorem 1.1 of Srimani, Verstraëte and Yang, at degree four, gives \(E(H)\ge (3/2)^{|B|}(4/3)^{3\ell(H)}\). Combining this with the counting identity and Jensen's inequality yields
\[
E(G_L)^{1/N}\ \ge\frac32\exp\!\left(3\log(4/3)\,\frac{\mathbb E[\ell(H)]}{N}\right).
\]
Their proof pairs one vertex at a time. Pairing one whole sublattice before applying the theorem permits the extra cycle contributions below. [Srimani, Verstraëte and Yang, Theorem 1.1 and Section 2.2](https://arxiv.org/html/2611.29726v1)

## Contributions from two hexagons

An original simple \(2k\)-cycle survives as a simple \(k\)-cycle if the prescribed two edges are matched at each of its \(k\) vertices in \(A\). This occurs with probability \(3^{-k}\), and its contribution to \(\ell(H)\) is \(3^{-k}\) on that event. For lengths 6 through 34, the original contributions per vertex therefore sum to \(\sum_{i=6,8,\ldots,34} p_i 3^{-i}\), where \(p_i\) is the number of \(i\)-cycles per lattice vertex. The certificate reads the published \(p_i\) values as exact integers and independently verifies the normalization for lengths 6, 8 and 10 by enumeration through a fixed vertex. [Guttmann and Jensen, Appendix Table 12](https://bpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/appendixstandalone.pdf#page=13)

There are 12 unordered pairs of hexagons meeting only at a fixed vertex in \(A\). The exact depth-six enumeration in the certificate verifies this. For each pair, the four edges at their common vertex can be paired crosswise in two ways. Each cross-pairing joins the two hexagons into a closed trail whose six \(B\) vertices are all distinct. It therefore gives a simple 6-cycle in \(H\) when the five required pairings in \(A\) occur. Those pairings are at the common vertex and the four other \(A\) vertices. The expected contribution is \(3^{-5}\,3^{-6}=3^{-11}\) for each cross-pairing.

There is no double counting. The labelled edges of an \(H\)-cycle identify its lifted edge paths in \(G_L\). These two-hexagon lifts repeat one \(A\)-vertex exactly once, which distinguishes them from all the original simple cycles. The repeated vertex and the two portions between its visits determine the center and the two original hexagons, and the connections at that center determine the cross-pairing. Consequently the new contribution is \(12\cdot2\cdot(|A|/N)\cdot3^{-11}=12\cdot3^{-11}\) per lattice vertex. This calculation holds for every \(L>34\), so the bound passes to \(w\) as \(L\) grows.

## Exact arithmetic

Run the certificate with the Python standard library.

~~~text
python3 -I run.py
~~~

It sums the cycle contributions as exact fractions. The six positive terms of the log series \(2\sum_{j\ge0}(1/7)^{2j+1}/(2j+1)\) give a lower bound for \(\log(4/3)\). The terms of degrees zero through five in the exponential series then give a lower bound for the exponential of the resulting nonnegative exponent. Finally the code rounds the lower endpoint downward to ten decimal places and prints the interval using rational strings.
