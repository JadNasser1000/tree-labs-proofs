# Hennig’s spin–charge bound for evolving horizons

Jad Nasser

In 2014, Jörg Hennig derived a sharp relation between horizon area, angular momentum and charge for Kerr–Newman–anti-de Sitter black holes. He asked whether inequality (24) extends beyond that family. The theorem below establishes it for stable, axisymmetric spherical horizons, including those in dynamical spacetimes. [Hennig’s paper, p. 6](https://arxiv.org/pdf/1402.5198#page=6)

[Full paper](paper/main.pdf) · [Lean theorem](lean/KerrNewmanAdSMOTS/Hennig.lean#L88) · [Build instructions](README.md#reproduce-the-proof)

## Theorem

Let a smooth axisymmetric spherical marginally outer trapped surface be stable in the past-null direction in four-dimensional Einstein–Maxwell gravity with negative cosmological constant $\Lambda$. Assume any additional matter satisfies the dominant energy condition. Write $A$ for the area, $J$ for total angular momentum and $Q^2=Q_E^2+Q_M^2$ for the sum of the squared electric and magnetic charges. Then

$$
(8\pi J)^2+(4\pi Q^2)^2
\le A^2\left(1-\frac{\Lambda A}{4\pi}\right)
\left(1-\frac{\Lambda A}{12\pi}\right)
-\frac{2}{3}\Lambda A^2 Q^2.
$$

Extreme Kerr–Newman–anti-de Sitter horizons attain equality.

## How the bound follows from stability

Set $\mu=-\Lambda A/(4\pi)$, $q=4\pi Q^2/A$ and $j=8\pi J/A$. In area coordinates $x\in[-1,1]$, test the stability inequality with $\sqrt{1+\gamma x^2}$ for each $\gamma>0$. Completing squares in the rotation and electromagnetic terms gives a nonnegative remainder for both signs of $\sqrt{\gamma}$. Section 3 derives the resulting estimate. [Full derivation](paper/main.tex#L237)

$$
2\sqrt{\gamma}\,|j|\le (1+\mu-q)+\gamma(1+\mu/3+q).
$$

Write $a=1+\mu-q$ and $b=1+\mu/3+q$. Sending $\gamma$ to zero gives $a\ge0$, and $\Lambda<0$ gives $b>0$. If $a>0$, choosing $\gamma=a/b$ yields $j^2\le ab$. If $a=0$, divide by $\sqrt{\gamma}$ and send $\gamma$ to zero to get $j=0$. In both cases, expanding $ab$ and restoring units gives the displayed horizon inequality.

## What Lean checks

The Lean theorem derives the negative-$\Lambda$ bound from the chartwise Einstein–Maxwell and stability hypotheses. Section 4 of the manuscript gives the written proof characterizing equality. [Lean theorem](lean/KerrNewmanAdSMOTS/Hennig.lean#L88) · [Formalization scope](paper/main.tex#L475)
