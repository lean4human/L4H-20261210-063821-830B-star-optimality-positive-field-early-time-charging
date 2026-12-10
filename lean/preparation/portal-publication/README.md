# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sarkis–Prośniak–Nigro–Tkatchenko star optimality for early-time charging at positive local field

## Original statement

    Define the mode energies, squared overlaps and active set by
    $$
    E_k^G(h)=\frac{N}{M}\varepsilon_k+h,\qquad
    w_k=(\mathbf{1}^{\mathsf T}u_k)^2,\qquad
    K_-^G(h)=\{k:E_k^G(h)<0\}.
    $$
    For $K_-^G(h)\ne\varnothing$, define the spectral ratio in equation (16) by
    $$
    R_G(h)=
    \frac{\sum_{k\in K_-^G(h)}w_k E_k^G(h)}
         {\sum_{k\in K_-^G(h)}E_k^G(h)}.
    $$
    
    Let $S_N=K_{1,N-1}$ be the star. Its active set is nonempty for $0<h<N/\sqrt{N-1}$. For every $N$, $G$ and $h$ as above with $0<h<N/\sqrt{N-1}$ and $K_-^G(h)\ne\varnothing$, does the star maximize the ratio in the sense that
    $$
    R_G(h)\le R_{S_N}(h)=\frac{N}{2}-\sqrt{N-1}\,?
    $$

## Source or original work

    Sarkis, Prośniak, Nigro and Tkatchenko, Star Topology Optimizes the Charging Power of Quantum Batteries, arXiv:2603.10853v1, §II.C, Claim 1(i), p. 3. This question takes the positive-field case in §III.C and uses the spectral ratio in equation (16). When the other protocol parameters are fixed with $L\ge 1$ and $\kappa\ne 0$, equation (15) assigns this ratio the graph-independent prefactor $L\kappa^2$ in the leading term. Theorem 1 treats $h=0$. Observation 2 evaluates the star for $0<h<N/\sqrt{N-1}$.

## Definitions and assumptions

    Let $N\ge 2$ and let $G$ be any simple undirected unweighted graph on $N$ vertices with $M\ge 1$ edges. Let $(u_k)_{k=1}^N$ be an orthonormal eigenbasis of its adjacency matrix with eigenvalues $(\varepsilon_k)_{k=1}^N$, counted with multiplicity. Let $\mathbf{1}$ be the all-ones vector, and use the same positive local field $h$ for $G$ and the star.
