# An error bound for the simplex trapezoidal rule

Let \(S\subset\mathbb R^n\) be a full-dimensional simplex with vertices \(v_0,\ldots,v_n\), volume \(V\), and diameter \(D\). Suppose that the derivative of \(f\) is \(M\)-Lipschitz on \(S\). This holds, for example, if \(f\) has Hessian operator norm at most \(M\) on \(S\). Then

\[
\left|\int_S f(x)\,dx-\frac{V}{n+1}\sum_{i=0}^n f(v_i)\right|
\le \frac{MVD^2}{2}.
\]

This gives the loose derivative-dependent bound requested in the original question. The volume factor \(V\) contains the absolute value of the augmented vertex determinant divided by \(n!\), so \(V/(n+1)\) is the vertex weight for ordinary Lebesgue integration. [MathOverflow 431214](https://mathoverflow.net/questions/431214/error-estimation-for-numeric-quadrature-on-an-n-simplex), [Guessab and Schmeisser, *Sharp Error Estimates for Interpolatory Approximation on Convex Polytopes*](https://doi.org/10.1137/S0036142903435958)

Let \(\lambda_i\) be the barycentric coordinates and define the affine interpolant \(L(x)=\sum_i\lambda_i(x)f(v_i)\). Each coordinate has integral \(V/(n+1)\). Indeed, exchanging any two simplex vertices gives an affine involution preserving the simplex and exchanging their barycentric coordinates. Its linear determinant has absolute value one. Thus all the coordinate integrals coincide, and their sum is \(V\).

For a point \(x\in S\), Taylor’s formula along the segment from \(x\) to \(v_i\) gives a remainder of absolute value at most \(M\|v_i-x\|^2/2\). Multiply the Taylor identities by \(\lambda_i(x)\) and sum. Since \(\sum_i\lambda_i(x)(v_i-x)=0\), the linear terms cancel. The weights are nonnegative and sum to one, so

\[
|L(x)-f(x)|\le \frac{M}{2}\sum_i\lambda_i(x)\|v_i-x\|^2
\le \frac{MD^2}{2}.
\]

Integrating this inequality proves the bound. The Lean formalization verifies the barycentric integrals, the segment Taylor bound, and their combination in the Euclidean simplex theorem.

For a family of similar simplices, \(D\) scales like \(V^{1/n}\), so the bound has order \(V^{1+2/n}\) for fixed derivative bound. Shape matters. For example, the triangle with vertices \((0,0),(L,0),(0,2/L)\) has area one, and \(f(x,y)=x^2\) has Hessian norm two. The vertex rule is \(L^2/3\), while the integral is \(L^2/6\). Its error grows without bound as \(L\) increases.
