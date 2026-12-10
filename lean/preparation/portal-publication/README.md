# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Stocke’s OEIS A084068 greatest common divisor conjecture

## Original statement

    Let $a(n)$, $b(n)$ and $c(n)$ be the terms at index $n$ of OEIS A084068, A001108 and A001109, respectively. Prove that
    $$\gcd(b(n),c(n))=a(n) \qquad \text{for every integer } n\ge 1.$$

## Source or original work

    Joseph A. Stocke, conjecture in The On-Line Encyclopedia of Integer Sequences, A084068 (July 28, 2025). FORMULA (%F), final line, “Conjecture: a(n) = gcd(A001108(n), A001109(n)).” OFFSET (%O) gives starting index 1. https://oeis.org/A084068

## Definitions and assumptions

    Let $P_n$ be the Pell numbers (A000129) and $Q_n$ the companion Pell numbers (A001333), with initial values
    $$P_0=0,\quad P_1=1,\qquad Q_0=Q_1=1.$$
    For every natural number $n$, both sequences satisfy
    $$R_{n+2}=2R_{n+1}+R_n.$$
    For $n\ge 1$, the three OEIS entries give the formulas
    $$
    \begin{aligned}
    a(n)&=\begin{cases}P_n&\text{if }2\mid n,\\ Q_n&\text{otherwise},\end{cases}\\
    b(n)&=\begin{cases}2P_n^2&\text{if }2\mid n,\\ Q_n^2&\text{otherwise},\end{cases}\\
    c(n)&=P_nQ_n.
    \end{aligned}
    $$
