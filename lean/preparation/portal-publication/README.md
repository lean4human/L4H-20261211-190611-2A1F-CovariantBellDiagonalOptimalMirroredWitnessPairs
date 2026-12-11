# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Higher-dimensional covariant Bell-diagonal pairs of optimal mirrored entanglement witnesses

## Original statement

    Does there exist a natural number $d>3$, a real number $\mu\ge 0$, and two optimal entanglement witnesses $W$ and $M$ on $\mathbb C^d\otimes\mathbb C^d$ such that both are covariant and Bell-diagonal in the basis specified below and satisfy $W+M=\mu(I_d\otimes I_d)$?

## Source or original work

    Seong, Bera, Hiesmayr, Chruściński and Bae, Mirrored Entanglement Witnesses for Multipartite and High-Dimensional Quantum Systems. Section Six, Open Problems, item one, final sentence on page twenty-one. The Weyl basis and covariance are defined at the start of Section Four on page seventeen.

## Definitions and assumptions

    A density matrix $\rho$ is positive semidefinite with $\operatorname{tr}(\rho)=1$. A Hermitian operator $X$ is block-positive if $(x\otimes y)^\dagger X(x\otimes y)\ge 0$ for all $x,y\in\mathbb C^d$. It is an entanglement witness if it is block-positive and $\operatorname{tr}(X\rho)<0$ for some density matrix $\rho$. A witness $X$ is optimal if $X-\varepsilon P$ fails to be block-positive for every real $\varepsilon>0$ and every nonzero positive semidefinite operator $P$.
    
    Use the same computational basis $(e_j)_{j=0}^{d-1}$ in both factors. With $\omega=\exp(2\pi i/d)$, define
    $$
    \psi_{mk}=\frac{1}{\sqrt d}\sum_{j=0}^{d-1}\omega^{mj}e_j\otimes e_{(j+k)\bmod d},\qquad 0\le m,k<d .
    $$
    A Hermitian operator $X$ is Bell-diagonal when $X=\sum_{m,k=0}^{d-1}c_{mk}\psi_{mk}\psi_{mk}^\dagger$ for real coefficients $c_{mk}$. It is covariant when $(U\otimes\overline U)X(U\otimes\overline U)^\dagger=X$ for every diagonal unitary $U$ in the computational basis. Here $\overline U$ is entrywise complex conjugation.
