# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schreyer, Paulin and Trutschnig’s conjecture on rank correlation bounds for Archimedean copulas

## Original statement

    For a bivariate copula $A$, write $\mu_A$ for its probability measure on the unit square. Define Kendall’s tau and Spearman’s rho by
    
    $$
    \tau(A)=4\int_{[0,1]^2} A(u,v)\,d\mu_A(u,v)-1,
    \qquad
    \rho(A)=12\int_{[0,1]^2} uv\,d\mu_A(u,v)-3.
    $$
    
    The conjecture asserts that every bivariate Archimedean copula $A$ satisfies
    
    $$
    L_{\mathrm{ar}}\bigl(\tau(A)\bigr)\le \rho(A)<-\Phi\bigl(-\tau(A)\bigr).
    $$
    
    Here the lower bound is given by
    
    $$
    L_{\mathrm{ar}}(t)=
    \frac{7t-2t^3}{5}\mathbf{1}_{[0,1]}(t)
    +\frac{31t-11t^3}{20}\mathbf{1}_{[-1,0)}(t).
    $$
    
    where $\mathbf{1}_S$ denotes the indicator of $S$. The function $\Phi$ on $[-1,1]$ is given by
    
    $$
    \begin{aligned}
    \Phi(-1)&=-1,\\
    \Phi(x)&=\Phi_n(x)
    \quad\text{if }n\in\mathbb Z,\ n\ge 2,\quad
    \frac{2-n}{n}\le x\le\frac{2-(n-1)}{n-1},\\
    \Phi_n(x)&=-1-\frac{4}{n^2}+\frac{3}{n}+\frac{3x}{n}
    -\frac{n-2}{\sqrt{2}\,n^2\sqrt{n-1}}(n-2+nx)^{3/2}.
    \end{aligned}
    $$
    
    The adjacent formulas agree at shared endpoints.

## Source or original work

    Manuela Schreyer, Roland Paulin, Wolfgang Trutschnig, On the exact region determined by Kendall’s tau and Spearman’s rho. Conjecture C three in Section Six on printed page eighteen of the April 2017 arXiv version.

## Definitions and assumptions

    Both coordinate marginals of $\mu_A$ are uniform on $[0,1]$, and
    
    $$
    A(u,v)=\mu_A([0,u]\times[0,v]),\qquad u,v\in[0,1].
    $$
    
    In the standard bivariate definition, $A$ is Archimedean if it has a continuous, convex, nonincreasing inverse generator $\psi\colon[0,\infty)\to[0,1]$ with $\psi(0)=1$ and $\lim_{t\to\infty}\psi(t)=0$, such that
    
    $$
    A(\psi(s),\psi(t))=\psi(s+t)\qquad\text{for all }s,t\ge 0.
    $$
    
    The definition includes generators that reach zero at a finite argument.
