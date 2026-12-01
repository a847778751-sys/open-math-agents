# Polynomial degree of a hypothetical optimal Johnson coloring

Let \(k\ge 2\) and suppose \(p=k+1\) is prime. If \(J(2k,k)\) has a proper coloring with colors in \(\mathbb F_p\), its minimum total degree as a polynomial in the point indicators is exactly \(k\). In particular, no lower-degree polynomial gives the coloring sought in that parameter range. [Erdős problem 835](https://www.erdosproblems.com/835)

Write \(X\) for the ground set of size \(2k\). For functions on subsets of \(X\), define

\[
(Uh)(S)=\sum_{a\in S}h(S\setminus\{a\}),\qquad
(Dh)(S)=\sum_{a\notin S}h(S\cup\{a\}).
\]

The \(p\) extensions of each \((k-1)\)-set are pairwise adjacent in the Johnson graph, so a proper coloring \(f\) takes all \(p\) values there. Since \(p\) is odd, their sum is zero in \(\mathbb F_p\). Thus \(Df=0\) on the \((k-1)\)-layer.

Suppose a polynomial of degree less than \(k\) represents \(f\). When evaluated on indicator vectors, each monomial is a scalar times \(\mathbf 1_{T\subseteq S}\) with \(|T|<k\). On the \(k\)-layer this function is \(U\bigl(\mathbf 1_{T\subseteq S}/(k-|T|)\bigr)\), because exactly \(k-|T|\) of the one-point deletions still contain \(T\). The denominator is invertible in \(\mathbb F_p\). By summing these expressions we obtain \(f=Ug\) on the \(k\)-layer for some \(g\), hence \(DUg=0\) on the \((k-1)\)-layer.

At a set \(S\) of size \(r\), both \(DUh\) and \(UDh\) count each one-point swap once. Their terms with no change to \(S\) occur \(2k-r\) and \(r\) times, respectively. Therefore

\[
(DUh)(S)-(UDh)(S)=(2k-2r)h(S).
\]

Let \(g_j=D^j g\) on the layer of size \(r=k-1-j\). The preceding identity and induction give

\[
DU g_j=-j(j+1)g_j,\qquad UDg_j=-(j+1)(j+2)g_j
\]

on that layer. The first equality starts with \(DUg=0\). Subtracting \((2k-2r)g_j\) gives the second equality, and applying \(D\) to the second gives the first equality at the next layer. When \(r\ge1\), the coefficient \(-(j+1)(j+2)\) is nonzero in \(\mathbb F_p\), because \(1\le j+1<j+2\le k<p\). On the zero layer \(g_{k-1}\) is constant. The second equality now forces each \(g_j\) to be constant by induction back up the layers, since applying \(U\) to a constant gives a constant on the next layer. It follows that \(f=Ug\) is constant on the \(k\)-layer, contradicting properness.

Conversely, for any function \(f\) on the \(k\)-layer, the polynomial \(\sum_{|T|=k}f(T)\prod_{a\in T}x_a\) has degree at most \(k\) and evaluates to \(f(S)\) on the indicator of any \(k\)-set \(S\). Consequently degree \(k\) is both necessary and sufficient for any hypothetical proper \(p\)-coloring.
