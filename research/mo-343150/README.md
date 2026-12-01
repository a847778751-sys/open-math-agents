# An infinite finitely presented astral monoid

There is an infinite finitely presented monoid in which every finite list of elements lies in a common left translate of a fixed finite set. The finite set may depend on the length of the list. This answers Ville Salo’s existence question. [MathOverflow 343150](https://mathoverflow.net/questions/343150/are-there-finitely-presented-astral-monoids)

## Presentation

Take twelve generators, six named \(g_0,g_1,p,s,t,u\) and a second copy \(\ell_a\) of each of those six. For any generator \(a\), define words \(L(a),R(a)\) by

\[
L(a)=\ell_a\quad(a\in\{g_0,g_1,p,s,t,u\}),\qquad
L(\ell_a)=t\ell_a u,\qquad R(a)=sL(a)s.
\]

Impose the two relations \(pg_0=pg_1=1\) and the following four relations for each of the twelve generators.

\[
L(a)g_0=g_0a,\qquad L(a)g_1=g_1,\qquad
R(a)g_0=g_0,\qquad R(a)g_1=g_1a.
\]

This is a finite presentation with at most fifty relations.

## Astrality

For a word \(w\), let \(L(w)\) and \(R(w)\) be obtained by replacing each letter by its respective word. The defining relations imply \(L(w)g_0=g_0w\) and \(L(w)g_1=g_1\) by induction on word length. Likewise, \(R(w)g_0=g_0\) and \(R(w)g_1=g_1w\). It follows that for any two words \(v,w\), the element \(z=pL(v)R(w)\) satisfies \(zg_0=v\) and \(zg_1=w\) in the presented monoid.

For each list length \(k\), choose the fixed set \(F_k=\{g_1^i g_0:0\le i<k\}\). To realize a list of length \(k+1\), first choose an element realizing its last \(k\) entries. Interpolate between the first entry and that element by the two-selector construction. Multiplying this interpolant by \(g_0\) gives the first entry, and multiplying by \(g_1^{i+1}g_0\) gives entry \(i+1\). The empty list requires no condition. Thus the presented monoid is astral.

## Infinitude

Interpret the generators as maps of infinite binary streams, multiplying maps by \((fg)(x)=f(g(x))\). The map \(g_i\) prefixes bit \(i\), \(p\) drops the first bit, and \(s\) flips the first bit. The map \(t\) sends \(0x\), \(10x\), and \(11x\) to \(00x\), \(01x\), and \(1x\), respectively. These two triples of cylinders each partition the space, and \(u\) is the inverse of \(t\).

For a map \(f\), its left localization sends \(0x\) to \(0f(x)\) and fixes the entire first-bit-one cylinder. Interpret \(\ell_a\) as the left localization of \(a\). Conjugating this map by \(t\) and \(u\) places its action inside the cylinder \(00x\). It sends \(00x\) to \(00a(x)\) and fixes \(01x\) and \(1x\). This is exactly the left localization of \(\ell_a\). Consequently \(L(a)\) acts as left localization for every generator, and \(R(a)\) acts as right localization by the bit flip. All defining relations hold.

The images of the elements \(g_0^j\) are distinct. Applied to the all-ones stream they give exactly \(j\) leading zeroes. Hence the presented monoid has infinitely many elements.

## Lean verification

Run `lake exe cache get` and `lake build` with the pinned Lean toolchain. The existence theorem is `AstralMonoid.exists_infinite_finitelyPresented_astral` in `AstralCantorPresentation.lean`. The same module checks the bound of fifty relations.

The model uses the standard binary prefix maps. The monoid of all finite complete binary prefix replacements is also infinite and astral, as formalized in `AstralPrefixMonoid.lean`. Its finite presentability follows from de Witt and Elliott, *Finite Presentability of Brin-Higman-Thompson Monoids via Free Jónsson–Tarski Algebras*, Theorem 1.2 and Corollary 6.9, with their composition convention reversed. The explicit twelve-generator construction above supplies its own finite presentation directly. [de Witt and Elliott](https://arxiv.org/abs/2303.16044v6)
