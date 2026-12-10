# Exact slopes for two restricted spinning modular-bootstrap problems

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://arxiv.org/abs/1608.06241) · [Build instructions](README.md#reproduce-the-proof)

For the two families studied here the limiting reciprocal gap slope is

$$
\frac{12\pi^2}{\pi^2+4\operatorname{arsinh}^2(1)}.
$$

The first family allows continuous spin. The second uses integer spin and rational cusps with a period condition. The latter result includes fixed denominator cutoffs and cutoffs eventually bounded by $(1-\epsilon)\log c$ for fixed $\epsilon>0$. The unrestricted integer-spin optimum remains open.

The lower bound follows from an averaged harmonic-measure estimate on a slit strip. For the matching bound the proof constructs radial negative Fourier eigenfunctions with positive signed vacuum and controlled sign throughout the exterior region. The proof projects cover both the continuous-spin endpoint and the specified rational-cusp regimes.

## Lean statements

- [ModularTwelve.main_CS and ModularTwelve.allcusp](lean/TrialEndpoint.lean)
- [ModularTwelve.cusp_slope_of_period_alternatives](lean/PeriodSlope.lean)
