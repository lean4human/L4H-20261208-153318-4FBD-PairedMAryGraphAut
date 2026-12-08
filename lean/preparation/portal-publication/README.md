# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The automorphism group functor of paired m-ary evolution algebras from strongly connected digraphs (KMV Question 43)

## Original statement

    Let \(H=\operatorname{Aut}(\Gamma)\), with group multiplication given by composition. Write \(\operatorname{Aut}_R(A_{\Gamma,m}\otimes_K R)\) for the group of \(R\)-linear equivalences preserving the \(m\)-linear product. For every commutative \(K\)-algebra \(R\), does the rule
    \[
    e_v\longmapsto z\sum_{\sigma\in H}q_\sigma e_{\sigma(v)},\qquad
    f_v\longmapsto z\sum_{\sigma\in H}q_\sigma f_{\sigma(v)}
    \]
    give a group isomorphism from the pairs \((z,q)\) onto \(\operatorname{Aut}_R(A_{\Gamma,m}\otimes_K R)\), where \(z\in R^\times\) satisfies \(z^{m-1}=1\), and \(q=(q_\sigma)_{\sigma\in H}\) is a family in \(R\) satisfying \(q_\sigma^2=q_\sigma\), \(q_\sigma q_\tau=0\) for \(\sigma\ne\tau\), and \(\sum_{\sigma\in H}q_\sigma=1\)? The required law is
    \[
    (z,q)(w,r)=(zw,s),\qquad s_\upsilon=\sum_{\sigma\in H}q_\sigma r_{\sigma^{-1}\upsilon}.
    \]
    For every \(K\)-algebra homomorphism \(g:R\to S\), the isomorphisms should commute with entrywise application of \(g\) to the automorphism matrices and with \((z,q)\mapsto(g(z),(g(q_\sigma))_{\sigma\in H})\) on the parameters.
    
    Does the underlying functor of points admit a natural representation by \(K[Z]/(Z^{m-1}-1)\otimes_K K^H\), where \(K^H\) is the algebra of functions from \(H\) to \(K\) with pointwise operations?

## Source or original work

    Ivan Kaygorodov, Cándido Martín González and Antonio Viruel, Evolution algebras: a survey of results and a list of open problems, arXiv:2610.22248v1 (15 October 2026), DOI 10.48550/arXiv.2610.22248. §2.2.6, printed p. 26, Question 43, second interrogative, restricted to the paired construction. The multiplication extends the binary construction in Theorem 10 on printed p. 10. The fixed scope is specified in the TrureTuring dossier.

## Definitions and assumptions

    Let \(K\) be a field, \(m\ge 2\) an integer, and \(\Gamma\) a finite nonempty strongly connected digraph without loops, with vertex set \(V\). The paired \(m\)-ary evolution algebra \(A_{\Gamma,m}\) has basis \((e_v,f_v)_{v\in V}\). Its symmetric \(m\)-linear product is zero on a basis tuple whose entries are not all equal. With \(x^{[m]}\) denoting the product with \(x\) in all \(m\) slots, its other basis products are
    \[
    e_v^{[m]}=e_v+f_v+\sum_{v\to w}e_w,\qquad f_v^{[m]}=e_v.
    \]
    Scalar extension uses the same structure constants on the paired \(R\)-basis. The quantifier over \(R\) includes rings with idempotent decompositions, nilpotents and the zero ring.
