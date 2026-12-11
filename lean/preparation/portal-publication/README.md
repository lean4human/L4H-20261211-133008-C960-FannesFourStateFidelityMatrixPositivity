# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The four-state fidelity matrix conjecture

## Original statement

    For an ensemble of four quantum states, define the Uhlmann fidelity and the weighted fidelity matrix.
    
    $$
    F(\rho,\sigma)=\bigl(\operatorname{Tr}\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}\bigr)^2,
    \qquad
    [C_F]_{ij}=\sqrt{p_i p_j}\,F(\rho_i,\rho_j).
    $$
    
    Is $C_F$ positive semidefinite for every such ensemble? The Lean target is the negative answer, that there exists an ensemble for which $C_F$ fails to be positive semidefinite.

## Source or original work

    Mark Fannes, Fernando de Melo, Wojciech Roga and Karol Życzkowski. Matrices of fidelities for ensembles of quantum states and the Holevo quantity. arXiv 1104.2271, version one, 12 April 2011. Section Four, first paragraph on page eighteen, after the proof of Proposition Six and before Figure Three.

## Definitions and assumptions

    For each positive integer $d$, the four $\rho_i$ are positive semidefinite complex matrices of trace one on $\mathbb C^d$. The real weights satisfy $p_i\geq 0$ and $\sum_{i=1}^4p_i=1$. The states may be mixed or singular, and weights may vanish. Matrix square roots are the positive semidefinite square roots.
