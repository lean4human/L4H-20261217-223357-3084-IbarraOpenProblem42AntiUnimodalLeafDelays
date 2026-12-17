# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ibarra et al.’s Open Problem 4.2 on anti-unimodal leaf delays

## Original statement

    Let $T$ be a finite plane rooted tree, and let $f$ assign a positive integer delay to each leaf. Suppose the delays, read from left to right, weakly decrease up to some leaf and weakly increase thereafter. Either endpoint may serve as the valley. For the root-only tree the delay sequence is empty.
    
    Must the delayed plucking polynomial $Q(T,f)$ be unimodal? In other words, must its coefficients, from the constant term through the degree, weakly increase to a peak and then weakly decrease?

## Source or original work

    Dionne Ibarra, Alex Landry, Gabriel Montoya-Vega and Józef H. Przytycki, Exploring Unimodality of the Plucking Polynomial with Delay Function, arXiv:2311.18059v1 (2023). Open Problem 4.2 is on p. 12. Definition 1.2 gives the right-edge count on p. 2, Definition 1.7 and Example 1.8 give the delayed recursion on p. 4, and §2.1 defines anti-unimodality on p. 5.

## Definitions and assumptions

    The root-only tree has polynomial $1$. At a tree with at least one edge, sum over the leaves $v$ of delay one. For each such leaf, remove $v$ and its incident edge. Multiply the polynomial of the resulting delayed tree by $q^{r(T,v)}$, where $r(T,v)$ counts the edges strictly to the right of the path from $v$ to the root in the current plane tree. Each surviving old leaf of delay $d$ receives delay $\max(1,d-1)$. Each newly exposed leaf other than the root receives delay one. If there are no eligible leaves, the empty sum is $0$. The zero polynomial is treated as unimodal.
