#!/usr/bin/env python3
"""Verification of the shear clause (#13): past-null versus spacelike stability.

Counterexample under past-null stability (time-symmetric, J = 0):

    h = dr^2 + b^2 e^{2u(r,x)} qhat(r),   K = 0,
    qhat = e^{2 r p} dx^2/(1-x^2) + e^{-2 r p} (1-x^2) dphi^2,   p = c (1 - x^2),
    E = (Q e^{-2u} / b^2) d/dr,   B = 0,   Q^2 = b^2 (1 - Lambda b^2),

with u solving the Hamiltonian constraint R_h = 2 Lambda + 2 |E|^2, u = u_r = 0 at r = 0.
The sphere Sigma = {r = 0} is a round minimal sphere of radius b with outgoing shear
|chi_k|^2 = p^2 != 0 that saturates the area-charge(-angular momentum) inequality.

Every check is exact (SymPy) unless marked numeric. Exit status 0 iff all checks pass.
"""
import sys
import mpmath as mp
import numpy as np
import sympy as sp

FAILED = []


def check(name, ok, detail=""):
    print(f"  {'PASS' if ok else 'FAIL'}: {name}{(' -- ' + detail) if detail else ''}")
    if not ok:
        FAILED.append(name)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


def scalar_curvature(g, X):
    """Scalar curvature of the metric matrix g in coordinates X (direct Christoffel route)."""
    n = len(X)
    gi = g.inv()
    Gam = [[[sum(gi[a, d] * (sp.diff(g[d, b], X[c]) + sp.diff(g[d, c], X[b]) - sp.diff(g[b, c], X[d]))
                 for d in range(n)) / 2 for c in range(n)] for b in range(n)] for a in range(n)]
    R = 0
    for b in range(n):
        for c in range(n):
            ric = 0
            for a in range(n):
                ric += sp.diff(Gam[a][b][c], X[a]) - sp.diff(Gam[a][b][a], X[c])
                for d in range(n):
                    ric += Gam[a][a][d] * Gam[d][b][c] - Gam[a][c][d] * Gam[d][b][a]
            R += gi[b, c] * ric
    return R


r, x, phi, eps = sp.symbols("r x phi epsilon", real=True)
b = sp.symbols("b", positive=True)
c, Lam = sp.symbols("c Lambda", real=True)
p = c * (1 - x**2)
Q2 = b**2 * (1 - Lam * b**2)
X3 = (r, x, phi)

print("=== [1/7] Geometry of the family qhat(r) ===")
qhat = sp.diag(sp.exp(2 * r * p) / (1 - x**2), sp.exp(-2 * r * p) * (1 - x**2))
check("det qhat = det Omega for every r", zero(qhat.det() - 1))
check("qhat(0) is the unit round metric", qhat.subs(r, 0) == sp.diag(1 / (1 - x**2), 1 - x**2))
dq = sp.diff(qhat, r)
S = sp.simplify(sum(qhat.inv()[i, i] ** 2 * dq[i, i] ** 2 for i in range(2)) / 4)
check("S = (1/4)|d_r qhat|^2 = 2 p^2", zero(S - 2 * p**2))
check("d_r qhat is trace-free", zero(sum(qhat.inv()[i, i] * dq[i, i] for i in range(2))))
# Regularity at the poles: sigma = p (dtheta^2 - sin^2 dphi^2) in X = sin(theta) cos(phi), Y = sin(theta) sin(phi).
th = sp.symbols("theta", positive=True)
Xc, Yc = sp.sin(th) * sp.cos(phi), sp.sin(th) * sp.sin(phi)
J = sp.Matrix([[sp.diff(Xc, th), sp.diff(Xc, phi)], [sp.diff(Yc, th), sp.diff(Yc, phi)]])
rho2 = Xc**2 + Yc**2
cart = sp.Matrix([[Xc**2 / (1 - rho2) - Yc**2, Xc * Yc / (1 - rho2) + Xc * Yc],
                  [Xc * Yc / (1 - rho2) + Xc * Yc, Yc**2 / (1 - rho2) - Xc**2]])
pulled = sp.simplify(J.T * cart * J)
target = sp.diag(sp.sin(th) ** 2, -sp.sin(th) ** 4)
check("sin^2(theta)(dtheta^2 - sin^2 dphi^2) is analytic in Cartesian charts at the poles",
      all(zero(sp.trigsimp(pulled[i, j] - target[i, j])) for i in range(2) for j in range(2)))

print("=== [2/7] Scalar curvature formula (generic u, direct Christoffel computation) ===")
u = sp.Function("u")(r, x)
h = sp.diag(1, b**2 * sp.exp(2 * u) * qhat[0, 0], b**2 * sp.exp(2 * u) * qhat[1, 1])
R_direct = scalar_curvature(h, X3)
R_qhat = scalar_curvature(qhat, (x, phi))
lap_u = sp.diff(qhat.inv()[0, 0] * sp.diff(u, x), x)  # det qhat = 1
R_formula = sp.exp(-2 * u) * (R_qhat - 2 * lap_u) / b**2 - 4 * sp.diff(u, r, 2) - 6 * sp.diff(u, r) ** 2 - S
check("R_h = e^{-2u}(R_qhat - 2 Lap_qhat u)/b^2 - 4 u_rr - 6 u_r^2 - S", zero(R_direct - R_formula))
check("R_qhat = 2 at r = 0", zero(R_qhat.subs(r, 0) - 2))

print("=== [3/7] Constraints: series solution of the Hamiltonian constraint, Gauss law ===")
N = 6


def residual(uexpr, curvature):
    return curvature.subs(u, uexpr).doit() - 2 * Lam - 2 * Q2 * sp.exp(-4 * uexpr) / b**4


def coeff(expr, k):
    return sp.simplify(sp.diff(expr, r, k).subs(r, 0) / sp.factorial(k))


useries = sp.Integer(0)
for n in range(2, N + 1):
    ck = coeff(residual(useries, R_formula), n - 2)
    useries += sp.factor(ck / (4 * n * (n - 1))) * r**n
u2 = sp.simplify(sp.diff(useries, r, 2).subs(r, 0) / 2)
check("u_2 = -p^2/4, i.e. u_rr(0) = -S/4", zero(u2 + p**2 / 4))
ok = all(coeff(residual(useries, R_formula), k) == 0 for k in range(0, N - 1))
check(f"constraint residual vanishes exactly through order r^{N-2} (series to r^{N})", ok)
# Independent high-precision test on the directly computed curvature: residual = O(r^{N-1}).
res_direct = residual(useries, R_direct)
vals = {x: sp.Rational(3, 10), c: sp.Rational(7, 10), b: sp.Rational(6, 5), Lam: -sp.Rational(3, 2)}
res_fn = sp.lambdify(r, res_direct.subs(vals), "mpmath")
mp.mp.dps = 60
e1, e2, e3 = (abs(res_fn(mp.mpf(1) / d)) for d in (50, 100, 200))
rate = mp.log(e2 / e3, 2)
check(f"direct Christoffel residual scales as r^{N-1}: |res| = {mp.nstr(e1, 3)}, {mp.nstr(e2, 3)}, "
      f"{mp.nstr(e3, 3)} at r = 1/50, 1/100, 1/200 (observed order {mp.nstr(rate, 5)})",
      abs(rate - (N - 1)) < 0.05)
print("     u = " + str(sp.collect(sp.expand(useries.subs({b: 1})), r)).replace("**", "^")[:150] + " ...  (b = 1)")
sqrt_h = b**2 * sp.exp(2 * u)
Er = sp.sqrt(Q2) * sp.exp(-2 * u) / b**2
check("Gauss law div_h E = 0 for every u", zero(sp.diff(sqrt_h * Er, r)))
check("|E|^2 = Q^2 e^{-4u}/b^4", zero(Er**2 - Q2 * sp.exp(-4 * u) / b**4))
print("  NOTE: momentum constraint and div B = 0 hold by inspection (K = 0, B = 0, E x B = 0); not computed.")
print("  NOTE: dominant energy condition holds by inspection (rho = |E|^2/(8 pi) >= 0 = |j|); not computed.")

print("=== [4/7] The sphere Sigma = {r = 0}: MOTS data and equality ===")
ulow = sum(coeff(useries, k) * r**k for k in (2, 3))  # enough for first variations at r = 0
h0 = h.subs(u, ulow).doit()
ind = h0.subs(r, 0)[1:, 1:]
check("induced metric is round of radius b", ind == sp.diag(b**2 / (1 - x**2), b**2 * (1 - x**2)))
A2 = (sp.diff(h0, r) / 2).subs(r, 0)[1:, 1:]
Hmean = sp.simplify(sum(ind.inv()[i, i] * A2[i, i] for i in range(2)))
check("mean curvature H = 0, so theta_k = theta_l = 0 (K = 0)", Hmean == 0)
A2sq = sp.simplify(sum(ind.inv()[i, i] ** 2 * A2[i, i] ** 2 for i in range(2)))
check("|A|^2 = 2 p^2; chi_k = A/sqrt(2) has |chi_k|^2 = p^2, not identically zero", zero(A2sq - 2 * p**2))
mu = -Lam * b**2
q = Q2 / b**2
check("charge saturation q = 1 + mu  (A = 4 pi b^2, mu = -Lambda A/4pi, q = 4 pi Q^2/A)", zero(q - (1 + mu)))
check("equality J_tot^2 = (1 + mu - q)(1 + mu/3 + q) with J = 0", zero((1 + mu - q) * (1 + mu / 3 + q)))
check("equality J^2 + q^2 = (1 + mu)(1 + mu/3) + (2/3) mu q with J = 0",
      zero(q**2 - (1 + mu) * (1 + mu / 3) - sp.Rational(2, 3) * mu * q))

print("=== [5/7] Stress tensor contractions and the past-null operator ===")
E2 = Q2 / b**4
# Orthonormal frame (n, nu, e1, e2); E = E_perp nu. T_ab = (1/4pi)(F_ac F_b^c - g_ab F^2/4).
Tnn = E2 / (8 * sp.pi)
Tnunu = -E2 / (8 * sp.pi)
Tnnu = 0
Tkl = (Tnn - Tnunu) / 2          # k = (n + nu)/sqrt2, l = (n - nu)/sqrt2
Tkk = (Tnn + 2 * Tnnu + Tnunu) / 2
check("8 pi T(k,l) = E_perp^2 and T(k,k) = 0", zero(8 * sp.pi * Tkl - E2) and Tkk == 0)
Gkl = Lam + 8 * sp.pi * Tkl
V_null = 1 / b**2 - 0 + 0 - Gkl  # (1/2) R_Sigma - |omega|^2 + div omega - G(k,l)
check("potential of L_{-l} vanishes identically: L_{-l} = -Laplacian, eigenfunction 1, lambda_1 = 0",
      zero(V_null))

print("=== [6/7] Spacelike operator: direct first variation of the mean curvature ===")
psi = sp.Function("psi")(x)
F = r - eps * psi
grad = [sp.diff(F, v) for v in X3]
hinv = h0.inv()
norm = sp.sqrt(sum(hinv[i, i] * grad[i] ** 2 for i in range(3)))
sq = sp.sqrt(h0.det())
Hgraph = sum(sp.diff(sq * hinv[i, i] * grad[i] / norm, X3[i]) for i in range(3)) / sq
dH = sp.diff(Hgraph.subs(r, eps * psi), eps).subs(eps, 0).doit()
lap_psi = sp.diff((1 - x**2) * sp.diff(psi, x), x) / b**2
check("d/d(eps) H[r = eps psi] = -Lap psi - p^2 psi  (so sqrt2 * delta_{psi nu} theta_k = -Lap psi - |chi_k|^2 psi)",
      zero(dH - (-lap_psi - p**2 * psi)))
ric_nn = (R_direct.subs(u, ulow).doit().subs(r, 0) - 2 / b**2 - A2sq) / 2  # Gauss equation, H = 0
check("Jacobi potential |A|^2 + Ric(nu,nu) = p^2 (Gauss equation cross-check)",
      zero(A2sq + ric_nn - p**2))
ray = -psi * (p**2 + 8 * sp.pi * Tkk)  # Raychaudhuri: delta_{psi k} theta_k
past_null = (-lap_psi - p**2 * psi) - ray  # delta_{-psi l} = sqrt2 delta_{psi nu} - delta_{psi k}
check("consistency: sqrt2 delta_{psi nu} theta_k - delta_{psi k} theta_k = -Lap psi = L_{-l} psi",
      zero(past_null + lap_psi))
ray_q = sp.integrate((-p**2).subs(c, 1), (x, -1, 1)) / 2
check("Rayleigh quotient of L_nu at psi = 1 is -(8/15) c^2 < 0", ray_q == -sp.Rational(8, 15))
viol = sp.integrate(p**2 + Q2 / b**4 - (1 / b**2 - Lam), (x, -1, 1))
check("symmetrized spacelike stability inequality fails at psi = 1 by int p^2 = (16/15) c^2",
      zero(viol - sp.Rational(16, 15) * c**2))

print("=== [+] Explicit extremal profile used in the rigidity theorem ===")
g_, mu_ = sp.symbols("gamma mu", positive=True)
q_ = (1 + mu_ - g_ * (1 + mu_ / 3)) / (1 + g_)
fext = (1 - x**2) * (3 + 3 * g_ + mu_ * g_ * (1 - x**2)) / (3 * (1 + g_ * x**2))
ode = (sp.diff(fext, x, 2) / 2 + g_ * x / (1 + g_ * x**2) * sp.diff(fext, x) + 2 * g_ / (1 + g_ * x**2) ** 2 * fext
       - (mu_ - (1 + g_) ** 2 * q_ / (1 + g_ * x**2) ** 2))
check("f_ext = (1-x^2)(3+3g+mu g(1-x^2))/(3(1+g x^2)) solves the rigidity ODE with q = (1+mu-g(1+mu/3))/(1+g)",
      zero(ode))
check("f_ext(+-1) = 0, f_ext'(+-1) = -+2",
      fext.subs(x, 1) == 0 and fext.subs(x, -1) == 0 and zero(sp.diff(fext, x).subs(x, 1) + 2)
      and zero(sp.diff(fext, x).subs(x, -1) - 2))

print("=== [7/7] Numeric principal eigenvalues on axisymmetric functions (b = 1) ===")
M = 40
xs, ws = np.polynomial.legendre.leggauss(200)
P = np.array([np.polynomial.legendre.Legendre.basis(l)(xs) * np.sqrt((2 * l + 1) / 2) for l in range(M)])
ok_null, ok_nu, lines = True, True, []
for cv in (0.1, 0.5, 1.0, 2.0):
    Vm = (P * (ws * (cv * (1 - xs**2)) ** 2)) @ P.T
    L0 = np.diag([l * (l + 1.0) for l in range(M)])
    lam_null = np.linalg.eigvalsh(L0)[0]
    lam_nu = np.linalg.eigvalsh(L0 - Vm)[0]
    ok_null &= abs(lam_null) < 1e-12
    ok_nu &= lam_nu < -8 * cv**2 / 15 + 1e-12
    lines.append(f"c={cv}: lambda_1(L_-l)={lam_null:+.1e}, lambda_1(sqrt2 L_nu)={lam_nu:+.6f} <= -8c^2/15={-8*cv**2/15:+.6f}")
for line in lines:
    print("     " + line)
check("lambda_1(L_{-l}) = 0 for every amplitude (numeric)", ok_null)
check("lambda_1(L_nu) < 0 and below the Rayleigh bound for every amplitude (numeric)", ok_nu)

print()
if FAILED:
    print(f"{len(FAILED)} CHECK(S) FAILED: " + "; ".join(FAILED))
    sys.exit(1)
print("ALL #13 SHEAR CHECKS PASSED.")
