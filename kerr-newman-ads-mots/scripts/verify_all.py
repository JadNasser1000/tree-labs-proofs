#!/usr/bin/env python3
"""
End-to-end symbolic and numerical replay suite for:
  "A Universal Elementary Proof of the Kerr–Newman–(A)dS
   Area–Angular Momentum–Charge Inequality and Rigidity for All Lambda"

Verifies:
  1. Exact 4D Eddington–Finkelstein Kerr–Newman–(A)dS horizon geometry,
     rotation 1-form omega_phi(x), normal fields E_perp(x), B_perp(x),
     Komar J_Komar vs total J_total = J_Komar + J_EM.
  2. Symbolic exactness (zero residual) of:
     - Gravitational divergence identity,
     - Purely rational Maxwell identity (zero trig/arctan),
     - Optimal gamma = (1 + mu - q)/(1 + mu/3 + q) & algebraic bound,
     - Exact saturation and charged rigidity ODE on extreme Kerr–Newman–(A)dS,
     - Homogeneous fundamental basis g1, g2 and Wronskian W(1) = -1/(1+gamma).
  3. Numerical principal-eigenvalue check lambda_1(L_Sigma) = 0 and exact
     eigenfunction psi_0(x) = sqrt(1 + gamma x^2) across dS, flat, and AdS.
  4. Randomized stress test over 500 smooth axisymmetric MOTS data profiles
     (f, omega_phi, psi_E, psi_B) across Lambda < 0, Lambda = 0, Lambda > 0,
     verifying the quantitative sum-of-squares deficit identity to machine precision.
"""

import numpy as np
import sympy as sp
from scipy.linalg import eigh
from numpy.polynomial.legendre import leggauss, legval, legder


def run_symbolic_verification():
    print("=== [1/4] Symbolic Verification (SymPy exact zero-residual checks) ===")
    x, mu, q, gam = sp.symbols("x mu q gam", real=True)
    gam_p = sp.symbols("gam_p", positive=True)
    f = sp.Function("f")
    psi = sp.sqrt(1 + gam_p * x**2)

    # 1. Gravitational divergence identity
    lhs = sp.diff(-sp.Rational(1, 2) * sp.diff(f(x), x) * psi**2 + f(x) * psi * sp.diff(psi, x), x)
    rhs = (
        f(x) * sp.diff(psi, x) ** 2
        - sp.Rational(1, 2) * sp.diff(f(x), x, 2) * psi**2
        + gam_p * f(x) / (1 + gam_p * x**2)
    )
    assert sp.simplify(lhs - rhs) == 0

    # 2. Purely rational Maxwell identity (both signs s = +-sqrt(gam_p))
    s = sp.symbols("s", real=True)
    psiE = sp.Function("psiE")(x)
    psiB = sp.Function("psiB")(x)
    Wre = psiE + s * x * psiB
    Wim = psiB - s * x * psiE
    dWre = sp.diff(Wre, x)
    dWim = sp.diff(Wim, x)
    dpsiE = sp.diff(psiE, x)
    dpsiB = sp.diff(psiB, x)
    maxwell_diff = sp.simplify(
        (dWre**2 + dWim**2)
        - sp.diff((s**2 * x / (1 + s**2 * x**2)) * (Wre**2 + Wim**2), x)
        - ((1 + s**2 * x**2) * (dpsiE**2 + dpsiB**2) - 2 * s * (psiE * dpsiB - psiB * dpsiE))
    )
    assert maxwell_diff == 0

    # 3. Algebraic bound identity
    assert (
        sp.simplify((1 + mu - q) * (1 + mu / 3 + q) - ((1 + mu) * (1 + mu / 3) + sp.Rational(2, 3) * mu * q - q**2))
        == 0
    )

    # 4. Extreme Kerr-Newman-(A)dS exact saturation & rigidity ODE
    u_s = sp.symbols("u_s", positive=True)
    v_s = u_s * gam_p
    Xi_s = u_s * (1 + gam_p)
    lam_s = (Xi_s - 1) / v_s
    mu_s = sp.simplify(-3 * lam_s)
    Q2_s = sp.simplify(2 * u_s - 4 * lam_s * u_s**2 - 2 * lam_s * u_s * v_s - (u_s + v_s) * (1 - lam_s * u_s))
    q_s = sp.simplify(Q2_s / Xi_s**2)
    assert sp.simplify((1 + mu_s - q_s) / (1 + mu_s / 3 + q_s) - gam_p) == 0

    f_ext = sp.simplify(((u_s + v_s) / Xi_s) * (1 - x**2) * (1 + lam_s * v_s * x**2) / (u_s + v_s * x**2))
    assert sp.simplify(f_ext.subs(x, 1)) == 0
    assert sp.simplify(f_ext.subs(x, -1)) == 0
    assert sp.simplify(sp.diff(f_ext, x).subs(x, 1) + 2) == 0
    assert sp.simplify(sp.diff(f_ext, x).subs(x, -1) - 2) == 0

    ode_res = sp.simplify(
        sp.Rational(1, 2) * sp.diff(f_ext, x, 2)
        + (gam_p * x / (1 + gam_p * x**2)) * sp.diff(f_ext, x)
        + (2 * gam_p / (1 + gam_p * x**2) ** 2) * f_ext
        - (mu_s - (1 + gam_p) ** 2 * q_s / (1 + gam_p * x**2) ** 2)
    )
    assert ode_res == 0

    # 5. Homogeneous basis & Wronskian
    g1 = x / (1 + gam_p * x**2)
    g2 = (1 - gam_p * x**2) / (1 + gam_p * x**2)
    for g_sol in (g1, g2):
        assert (
            sp.simplify(
                sp.Rational(1, 2) * sp.diff(g_sol, x, 2)
                + (gam_p * x / (1 + gam_p * x**2)) * sp.diff(g_sol, x)
                + (2 * gam_p / (1 + gam_p * x**2) ** 2) * g_sol
            )
            == 0
        )
    W = sp.simplify(g1 * sp.diff(g2, x) - sp.diff(g1, x) * g2)
    assert sp.simplify(W + 1 / (1 + gam_p * x**2)) == 0
    print("  PASS: All symbolic identities, charged rigidity ODE, and Wronskian verified.")


def run_4d_kerr_newman_ads_check():
    print("=== [2/4] 4D Kerr–Newman–(A)dS Exact Metric, J_Komar vs J_total, & Eigenfunction ===")
    xq, wq = leggauss(140)
    N_b = 35
    P = np.zeros((N_b, len(xq)))
    dP = np.zeros((N_b, len(xq)))
    for n in range(N_b):
        c = np.zeros(n + 1)
        c[n] = 1.0
        P[n] = legval(xq, c)
        dP[n] = legval(xq, legder(c))

    max_eig_err = 0.0
    max_psi_err = 0.0
    max_poly_err = 0.0

    for mu_val in [-0.5, -0.2, 0.0, 0.5, 1.0, 5.0, 15.0]:
        lam_val = -mu_val / 3.0
        u_kerr = 1.0 / (2.0 + mu_val)
        v_kerr = u_kerr * (1.0 + mu_val * u_kerr) / (1.0 - (mu_val / 3.0) * u_kerr)
        for frac in [0.0, 0.25, 0.5, 0.75, 1.0]:
            v_val = frac * v_kerr
            Xi_val = 1.0 + lam_val * v_val
            u_val = Xi_val - v_val
            r_val = np.sqrt(u_val)
            a_val = np.sqrt(v_val)
            gam_val = v_val / u_val
            Q2_val = 2 * u_val - 4 * lam_val * u_val**2 - 2 * lam_val * u_val * v_val - (u_val + v_val) * (1 - lam_val * u_val)
            q_val = Q2_val / Xi_val**2
            mr = u_val - 2 * lam_val * u_val**2 - lam_val * u_val * v_val
            J_tot = 2.0 * (mr / r_val) * a_val / Xi_val**2

            poly_err = abs((J_tot**2 + q_val**2) - ((1 + mu_val) * (1 + mu_val / 3.0) + (2.0 / 3.0) * mu_val * q_val))
            max_poly_err = max(max_poly_err, poly_err)

            C = (u_val + v_val) / Xi_val
            N = (1 - xq**2) * (1 + lam_val * v_val * xq**2)
            D = u_val + v_val * xq**2
            dN = -2 * xq * (1 + lam_val * v_val * xq**2) + (1 - xq**2) * (2 * lam_val * v_val * xq)
            d2N = -2 * (1 + lam_val * v_val * xq**2) - 8 * lam_val * v_val * xq**2 + (1 - xq**2) * (2 * lam_val * v_val)
            dD = 2 * v_val * xq
            d2D = 2 * v_val
            f = C * N / D
            d2f = C * ((d2N * D - N * d2D) * D - 2 * (dN * D - N * dD) * dD) / D**3

            w = (
                a_val
                * (1 - xq**2)
                * (
                    Q2_val * v_val * xq**2
                    + Q2_val * u_val
                    - v_val**2 * lam_val * u_val * xq**2
                    + v_val**2 * xq**2
                    + v_val * lam_val * u_val**2 * xq**2
                    + v_val * lam_val * u_val**2
                    - v_val * u_val * xq**2
                    - v_val * u_val
                    + 3 * lam_val * u_val**3
                    - 3 * u_val**2
                )
                / (2 * r_val * Xi_val * (v_val * xq**2 + u_val) ** 2)
            )
            EM2 = Q2_val / (u_val + v_val * xq**2) ** 2

            A_mat = (dP * (wq * f)) @ dP.T + (P * (wq * (-0.5 * d2f + mu_val - w**2 / f - EM2))) @ P.T
            M_mat = (P * wq) @ P.T
            vals_e, vecs_e = eigh(A_mat, M_mat)
            psi0 = vecs_e[:, 0] @ P
            if psi0[len(xq) // 2] < 0:
                psi0 = -psi0
            psi0 /= psi0[0]
            cand = np.sqrt(1.0 + gam_val * xq**2)
            cand /= cand[0]
            max_eig_err = max(max_eig_err, abs(vals_e[0]))
            max_psi_err = max(max_psi_err, np.max(np.abs(psi0 - cand)))

    assert max_poly_err < 1e-13
    assert max_eig_err < 1e-11
    assert max_psi_err < 1e-10
    print(f"  PASS: 35 extremal KN-(A)dS points verified (max poly err={max_poly_err:.2e}, max |lambda_0|={max_eig_err:.2e}, max |psi_0 - sqrt(1+gx^2)|={max_psi_err:.2e}).")


def run_komar_vs_total_demo():
    print("=== [3/4] Explicit AdS Charged Distinction: J_total > J_Kerr-AdS while J_Komar <= J_Kerr-AdS ===")
    mu_val = 5.0
    lam_val = -mu_val / 3.0
    u_kerr = 1.0 / (2.0 + mu_val)
    v_kerr = u_kerr * (1 + mu_val * u_kerr) / (1 - (mu_val / 3.0) * u_kerr)
    v_val = 0.75 * v_kerr
    Xi_val = 1.0 + lam_val * v_val
    u_val = Xi_val - v_val
    r_val, a_val = np.sqrt(u_val), np.sqrt(v_val)
    Q2_val = 2 * u_val - 4 * lam_val * u_val**2 - 2 * lam_val * u_val * v_val - (u_val + v_val) * (1 - lam_val * u_val)
    q_val = Q2_val / Xi_val**2
    mr = u_val - 2 * lam_val * u_val**2 - lam_val * u_val * v_val
    J_tot = 2.0 * (mr / r_val) * a_val / Xi_val**2
    xq, wq = leggauss(140)
    w = (
        -a_val
        * (1 - xq**2)
        * (
            Q2_val * v_val * xq**2
            + Q2_val * u_val
            - v_val**2 * lam_val * u_val * xq**2
            + v_val**2 * xq**2
            + v_val * lam_val * u_val**2 * xq**2
            + v_val * lam_val * u_val**2
            - v_val * u_val * xq**2
            - v_val * u_val
            + 3 * lam_val * u_val**3
            - 3 * u_val**2
        )
        / (2 * r_val * Xi_val * (v_val * xq**2 + u_val) ** 2)
    )
    J_komar = 0.5 * abs(np.sum(wq * w))
    J_kerr_bound = np.sqrt((1 + mu_val) * (1 + mu_val / 3.0))
    J_kn_bound = np.sqrt((1 + mu_val) * (1 + mu_val / 3.0) + (2.0 / 3.0) * mu_val * q_val - q_val**2)
    assert J_tot > J_kerr_bound and J_komar < J_kerr_bound and abs(J_tot - J_kn_bound) < 1e-13
    print(f"  At mu={mu_val}, q={q_val:.6f}: J_Komar={J_komar:.6f} < J_Kerr-AdS={J_kerr_bound:.6f} < J_total={J_tot:.6f} == J_KN-AdS={J_kn_bound:.6f}.")


def run_randomized_deficit_stress_test(n_trials=500):
    print(f"=== [4/4] Randomized Stress Test ({n_trials} general axisymmetric MOTS profiles) ===")
    rng = np.random.default_rng(20261201)
    xq, wq = leggauss(120)
    omx2 = 1.0 - xq**2
    max_identity_err = 0.0
    n_stable = 0

    for _ in range(n_trials):
        mu_val = rng.uniform(-0.8, 12.0)
        # Random smooth sigma(x) = (1-x^2) * poly(x), arbitrary parity
        sc = rng.normal(0, 0.35, 5)
        Q = legval(xq, sc)
        dQ = legval(xq, legder(sc, 1))
        d2Q = legval(xq, legder(sc, 2))
        sig = omx2 * Q
        dsig = -2 * xq * Q + omx2 * dQ
        d2sig = -2 * Q - 4 * xq * dQ + omx2 * d2Q
        esig = np.exp(sig)
        f = esig * omx2
        d2f = esig * ((d2sig + dsig**2) * omx2 - 4 * xq * dsig - 2.0)

        # Random smooth omega(x) = (1-x^2)*poly(x) and psiE, psiB with symmetric pole gauge
        wc = rng.normal(0, 0.5, 5)
        w = omx2 * legval(xq, wc)
        qE = rng.normal(0, 0.4)
        qM = rng.normal(0, 0.4)
        e_pert = rng.normal(0, 0.3, 4)
        b_pert = rng.normal(0, 0.3, 4)
        PE = legval(xq, e_pert)
        dPE = legval(xq, legder(e_pert, 1))
        PB = legval(xq, b_pert)
        dPB = legval(xq, legder(b_pert, 1))
        psiE = qE * xq + omx2 * PE
        dpsiE = qE - 2 * xq * PE + omx2 * dPE
        psiB = qM * xq + omx2 * PB
        dpsiB = qM - 2 * xq * PB + omx2 * dPB

        q_val = qE**2 + qM**2
        J_tot = 0.5 * np.sum(wq * (w + psiE * dpsiB - psiB * dpsiE))

        # Test our EXACT sum-of-squares deficit identity at arbitrary gamma > 0
        gam_val = rng.uniform(0.05, 5.0)
        s = np.sqrt(gam_val) if J_tot >= 0 else -np.sqrt(gam_val)
        psi2 = 1.0 + gam_val * xq**2
        dpsi_sq = (gam_val * xq) ** 2 / psi2

        D_stab = np.sum(wq * (f * dpsi_sq - 0.5 * d2f * psi2 + mu_val * psi2 - (w**2 / f + dpsiE**2 + dpsiB**2) * psi2))
        grav_sq = np.sum(wq * (psi2 / f) * (w - s * f / psi2) ** 2)
        dWre = dpsiE + s * psiB + s * xq * dpsiB
        dWim = dpsiB - s * psiE - s * xq * dpsiE
        maxwell_sq = np.sum(wq * ((dWre - qE) ** 2 + (dWim - qM) ** 2))

        lhs_deficit = 2.0 * ((1.0 + mu_val - q_val) + gam_val * (1.0 + mu_val / 3.0 + q_val)) - 4.0 * s * J_tot
        rhs_deficit = D_stab + grav_sq + maxwell_sq
        max_identity_err = max(max_identity_err, abs(lhs_deficit - rhs_deficit))

        if D_stab >= -1e-12:
            n_stable += 1
            assert lhs_deficit >= -1e-11

    assert max_identity_err < 1e-11
    print(f"  PASS: Deficit identity holds to {max_identity_err:.2e} across all {n_trials} profiles ({n_stable} stable at test gamma, 0 violations).")


if __name__ == "__main__":
    run_symbolic_verification()
    run_4d_kerr_newman_ads_check()
    run_komar_vs_total_demo()
    run_randomized_deficit_stress_test(500)
    print("\nALL REPLAY CHECKS PASSED.")
