# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Monotonicity of fidelity-based total anticoherence

## Original statement

    For every integer $N\ge 1$, identify the spin-$N/2$ space $\mathcal H_{N/2}$ with the symmetric subspace of $N$ qubits. For every integer $1\le t\le N$ and every density operator $\rho$ on $\mathcal H_{N/2}$, write $\rho_S$ for its embedded state and $\rho_t=\operatorname{Tr}_{N-t}(\rho_S)$ for the partial trace over $N-t$ qubits. View $\rho_t$ as an operator on the symmetric $t$-qubit space $\mathcal H_{t/2}$. Let $M_t=I_{t+1}/(t+1)$ be the maximally mixed state on that space. With the squared Uhlmann fidelity $F$ of Eq. (25), the total anticoherence candidate of Eq. (26) is
    $$
    \mathcal A_t^{T,F}(\rho)
    =\frac{(t+1)F(\rho_t,M_t)-1}{t}
    =\frac{(\operatorname{Tr}\sqrt{\rho_t})^2-1}{t}.
    $$
    Does every $\mathrm{SU}(2)$-covariant quantum channel $\Phi$ on $\mathcal H_{N/2}$ satisfy axiom $(\mathrm{T4})$ for every such $N$, $t$, and $\rho$?
    $$
    \mathcal A_t^{T,F}(\Phi(\rho))\ge \mathcal A_t^{T,F}(\rho).
    $$

## Source or original work

    Jérôme Denis, Tara Lacaille, John Martin, and Eduardo Serrano-Ensástiga. “Total, quantum, and classical measures of anticoherence for mixed spin states.” arXiv:2605.29436v1 (2026). § III.A.3, printed and PDF p. 6, left column, the paragraph containing “Concerning axiom” after Eqs. (26)–(28), where the authors discuss $(\mathrm{T4})$. Equation (25) on p. 5 defines the fidelity. § II.B, p. 3, Definition 2, Eqs. (7)–(8) and footnote 2 state the channel condition and order range. Equation (1) on p. 2 defines the reduction.

## Definitions and assumptions

    A density operator is a positive semidefinite operator of trace one. The square root $\sqrt{\rho_t}$ is its positive semidefinite matrix square root. The channel $\Phi$ is complex-linear, completely positive, and trace-preserving on the operators on $\mathcal H_{N/2}$. For every $u\in\mathrm{SU}(2)$, let $U_N(u)$ be the restriction of $u^{\otimes N}$ to the symmetric subspace. Covariance means that for every such $u$ and every operator $X$ on $\mathcal H_{N/2}$,
    $$
    \Phi\bigl(U_N(u)XU_N(u)^\dagger\bigr)=U_N(u)\Phi(X)U_N(u)^\dagger.
    $$
