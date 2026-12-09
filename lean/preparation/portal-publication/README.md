# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cycle overlap in all-terminal reliability bounds (Wu–Li–Luo–Lai, §4)

## Original statement

    Let \(G\) be a finite connected multigraph with \(n\) vertices and \(m\) edge labels. Each edge fails independently with the same probability \(q\). Let \(R_G(q)\) be the probability that the surviving spanning subgraph is connected, and write \(R_G(q)=(1-q)^{n-1}H_G(q)\) with \(H_i=[q^i]H_G(q)\).
    
    Take any binary cycle basis \((C_j)_{j\in I}\) and partition its index set into singletons and pairs of distinct indices. For a singleton whose cycle has length \(c\), use the factor \(1+(c-1)q\). For a pair whose cycles have lengths \(a,b\) and share \(t\) edge labels, use the factor
    \[
    1+(a+b-t-2)q+\left((a-1)(b-1)-\binom{t}{2}\right)q^2.
    \]
    Let \(P(q)\) be the product of these factors and let \(P_{\mathrm{len}}(q)=\prod_{j\in I}(1+(|C_j|-1)q)\). Does every such choice give
    \[
    H_i\le [q^i]P(q)\le [q^i]P_{\mathrm{len}}(q)\qquad\text{for every }i\ge 0,
    \]
    with the exact degree-one improvement
    \[
    [q]P_{\mathrm{len}}(q)-[q]P(q)=\sum_{\{j,k\}\text{ a paired block}} |C_j\cap C_k|?
    \]
    In particular, the degree-one bound is strictly smaller whenever at least one paired block shares an edge label.

## Source or original work

    Wu, Li, Luo, and Lai, Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths, arXiv:2611.12302v1 (2026). Section 4, first question (printed p. 16). Equations (1) and (3), Theorem 1.2, and Definition 2.1 give the reliability normalization, length-only bound, and binary cycle basis (pp. 2–4).

## Definitions and assumptions

    Loops and parallel edges are allowed, and parallel edges have distinct labels. A cycle is a nonempty closed walk with no repeated vertex other than the initial and final vertex and with no repeated edge. A loop and a pair of parallel edges can therefore be cycles. The cycle space over \(\mathbb F_2\) is spanned by the edge-indicator vectors of these cycles, and the basis consists of cycles whose vectors form a basis of that space. Each basis index occurs in exactly one block. Intersections and lengths count edge labels. Empty products equal 1.
