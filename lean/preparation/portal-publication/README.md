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
    
    Is $C_F$ positive semidefinite for every such ensemble? The Lean target states that $C_F$ is positive semidefinite for every such ensemble.

## Source or original work

    Mark Fannes, Fernando de Melo, Wojciech Roga and Karol Życzkowski. Matrices of fidelities for ensembles of quantum states and the Holevo quantity. arXiv 1104.2271, version one, 12 April 2011. Section Four, first paragraph on page eighteen, after the proof of Proposition Six and before Figure Three.

## Definitions and assumptions

    For each positive integer $d$, the four $\rho_i$ are positive semidefinite complex matrices of trace one on $\mathbb C^d$. The real weights satisfy $p_i\geq 0$ and $\sum_{i=1}^4p_i=1$. The states may be mixed or singular, and weights may vanish. Matrix square roots are the positive semidefinite square roots.

## Source attribution

Authors: Mark Fannes, Fernando de Melo, Wojciech Roga, Karol Życzkowski

Location: Section Four, first paragraph on page eighteen, after the proof of Proposition Six and before Figure Three.

The four authors suggest positivity for four mixed states. They establish positivity for three states by an entrywise product and prove it for pure-state ensembles and qubit ensembles in Propositions Six and Seven, respectively.

Previous manuscript commit: `ae293181dfdeac84c58bc9aa02e09f7fa1dc3198`

## 中文题面

对由四个量子态组成的系综，定义 Uhlmann 保真度和加权保真度矩阵。

$$
F(\rho,\sigma)=\bigl(\operatorname{Tr}\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}\bigr)^2,
\qquad
[C_F]_{ij}=\sqrt{p_i p_j}\,F(\rho_i,\rho_j).
$$

对每个这样的系综，$C_F$ 是否都半正定？Lean 目标断言每个这样的系综的 $C_F$ 均为半正定。

## Mathematical value

The conjecture asks whether positivity of the weighted fidelity matrix extends from ensembles of three states to four states in arbitrary finite dimension.

## 中文价值说明

该猜想把三态系综已知的加权保真度矩阵半正定性推进到四态情形，询问任意有限维数中是否仍成立。
