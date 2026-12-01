# Color-preserving point symmetries in Erdős problem 835

Consider a proper \((k+1)\)-coloring of \(J(2k,k)\) with \(k>0\). A point permutation preserving the color of every \(k\)-set has uniform cycle length dividing \(k\). Moreover, every prime \(p\) dividing its order satisfies

\[
p\mid k,\qquad p\mid \left(\frac{k}{p}+1\right),\qquad p^2\nmid k.
\]

In particular, a hypothetical seventeen-coloring at \(k=16\) has trivial color-preserving point symmetry group. The conclusions concern permutations that fix every color individually. [Erdős problem 835](https://www.erdosproblems.com/835)

## Uniform point cycles

Write \(\sigma\) for the point permutation. If a \(k\)-set meets one cycle in a nonempty proper consecutive segment, and meets all other cycles in either the full cycle or the empty set, then applying \(\sigma\) changes exactly one element of that set. The two \(k\)-sets are adjacent and share a color, which contradicts properness.

Take a union \(T\) of full cycles whose size is maximal subject to \(|T|\le k\). If \(|T|<k\), every outside cycle has length greater than \(k-|T|\). Adjoining a consecutive segment of exactly \(k-|T|\) points from one such cycle gives the forbidden configuration. Thus \(|T|=|T^c|=k\). If one cycle in \(T\) and one in \(T^c\) have different lengths, use \(T\) or \(T^c\) so that the shorter cycle is inside. Replace that full cycle by a segment of the same length from the longer outside cycle. This gives another forbidden configuration. Every inside cycle therefore has the same length as every outside cycle, proving uniformity. The common cycle length is the order of \(\sigma\), and \(T\) shows that it divides \(k\).

## A prime-order obstruction

Take a suitable power of \(\sigma\) to obtain a color-preserving permutation of order \(p\). By uniformity, all of its cycles have length \(p\), and \(k=pm\) for some \(m\ge1\). Fix a stable set \(S\) consisting of \(m-1\) cycles.

For any color \(i\), consider all \(k\)-sets of that color containing \(S\). Every \((k-1)\)-set above \(S\) extends to exactly one such \(k\)-set, since its \(k+1\) extensions form a clique using each color once. Each selected \(k\)-set has \(p\) such predecessors, one for each point outside \(S\) that can be deleted. Therefore the numbers of selected \(k\)-sets are equal across the \(k+1\) colors, and each is

\[
B=\frac{1}{k+1}\binom{k+p}{p}.
\]

Since \(k+1\equiv 1\pmod p\), the binomial congruence from \((1+x)^p\equiv 1+x^p\pmod p\) gives \(B\equiv m+1\pmod p\). In each color class the action above \(S\) has orbits of size one or \(p\). Thus if \(p\nmid m+1\), each color class must contain a fixed extension. A fixed extension adds a single full cycle from the complement of \(S\), which has only \(m+1\) cycles. Since \(m+1<k+1\), this is impossible. Hence \(p\mid m+1\), so \(p\nmid m\) and \(p^2\nmid k\).

If every prime dividing \(k\) occurs at least twice in \(k\), no prime can divide the order of a color-preserving point permutation. Its order is then one. This applies to \(k=16\).
