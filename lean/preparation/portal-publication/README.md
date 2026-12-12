# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict sign regularity of reciprocal q-gamma kernels at every order

## Original statement

    For every $0<q<1$, is the kernel $K_q(x,y)=1/\Gamma_q(x+y)$ strictly sign regular of every order on $(0,\infty)\times(0,\infty)$?
    
    Equivalently, for each such $q$ and every integer $m\ge 1$, does there exist a sign $\varepsilon\in\{-1,1\}$ such that every pair of real tuples $0<x_1<\cdots<x_m$ and $0<y_1<\cdots<y_m$ satisfies
    $$
    \varepsilon\,\det\!\left(\left[K_q(x_i,y_j)\right]_{i,j=1}^{m}\right)>0?
    $$
    The same sign must work for all choices of the two tuples at fixed $q$ and $m$.

## Source or original work

    Dmitrii Karp, Anna Vishnyakova and Yi Zhang, Unimodality preservation by ratios of functional series and integral transforms. Second arXiv version, March 2025, Section Three, Example Eight, page seven.

## Definitions and assumptions

    Let $q$ be real with $0<q<1$. For each real $z>0$, use the q-gamma function from Example Seven,
    $$
    \Gamma_q(z)=(1-q)^{1-z}\frac{(q;q)_\infty}{(q^z;q)_\infty},
    \qquad
    (a;q)_\infty=\prod_{k=0}^{\infty}(1-aq^k).
    $$
