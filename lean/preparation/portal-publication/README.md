# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s coefficient log-concavity conjecture for type B q-Stirling differences of the second kind

## Original statement

    Use Gy’s type B input
    $$x_i(q)=\sum_{d=0}^{i} q^{2d}\qquad(i\ge 1).$$
    Write $X_m=(x_1,\ldots,x_m)$ and let $h_r(X_m)$ be the complete homogeneous symmetric polynomial evaluated on this prefix. For positive $r$ its defining sum is
    $$h_r(X_m)=\sum_{1\le i_1\le\cdots\le i_r\le m} x_{i_1}\cdots x_{i_r},$$
    and $h_0(X_m)=1$. Form the second-kind triple-product difference in $\mathbb{R}[q]$.
    $$\begin{aligned}
    H^{n,p,j}(q)
    ={}&h_{n-p}(X_p)h_{p-j}(X_j)h_{n-j}(X_{j+1})\\
    &-h_{n-p}(X_{p+1})h_{p-j}(X_{j+1})h_{n-j}(X_j).
    \end{aligned}$$
    For each admissible triple let $a_k=[q^k]H^{n,p,j}(q)$. Let $D$ be the degree of the difference, with $D=0$ for the zero polynomial. Is the coefficient sequence $(a_0,\ldots,a_D)$ log-concave for every triple $1\le j\le p\le n$? Equivalently, does
    $$a_k^2\ge a_{k-1}a_{k+1}$$
    hold at every integer $1\le k<D$?

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), article A108, pp. 1–17. DOI 10.5281/zenodo.22082106. Section 5, the sentence reporting type B evidence across printed pages 15 and 16. The type B input and the complete homogeneous difference are on page 15. Section 3 on page 5 defines the symmetric polynomials.

## Definitions and assumptions

    Let $n,p,j$ be integers with $1\le j\le p\le n$. Take the coefficients of consecutive powers of $q$, including any intervening zeros.
