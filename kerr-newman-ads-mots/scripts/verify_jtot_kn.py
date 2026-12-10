"""Conventions check for J_tot on Kerr-Newman-(A)dS horizons, and the toroidal example.

Part 1. From the Kerr-Newman-(A)dS metric in ingoing coordinates (electric charge z), compute on the
horizon r = r_p:  omega_phi = -g(nabla_phi k, l),  E_perp = F(k, l),  and  B_perp = F_{x phi}/R0^2
(x = cos(theta), area form oriented as dx ^ dphi).  Then check symbolically that

    (1/2) int_{-1}^{1} ( omega_phi + psi_E psi_B' - psi_B psi_E' ) dx  =  - 8 pi (a m / Xi^2) / A

for every horizon (not only extremal ones), with the potentials in the symmetric pole gauge.

Part 2. Boosted planar AdS black hole with toroidal identifications: omega(eta) on a horizon cross-section
and the value of L_0 applied to the constant function.
"""
import sympy as sp

# ---------------- Part 1 ----------------
v, r, th, ph = sp.symbols('v r theta phi', real=True)
a, rp, z, x = sp.symbols('a r_p z x', positive=True)
m, Lam = sp.symbols('m Lambda', real=True)
X = [v, r, th, ph]
rho2 = r**2 + a**2*sp.cos(th)**2
Dr = (r**2 + a**2)*(1 - Lam*r**2/3) - 2*m*r + z**2
Dth = 1 + Lam*a**2*sp.cos(th)**2/3
Xi = 1 + Lam*a**2/3

def sym(u, w):
    return sp.Matrix(4, 4, lambda i, j: (u[i]*w[j] + u[j]*w[i])/2)

sig = [1, 0, 0, -a*sp.sin(th)**2/Xi]
tau = [a, 0, 0, -(r**2 + a**2)/Xi]
dr_, dth_ = [0, 1, 0, 0], [0, 0, 1, 0]
g = sp.simplify(-(Dr/rho2)*sym(sig, sig) + 2*sym(sig, dr_) + (rho2/Dth)*sym(dth_, dth_)
                + (Dth*sp.sin(th)**2/rho2)*sym(tau, tau))
Apot = [-(z*r/rho2)*c for c in sig]
F = sp.Matrix(4, 4, lambda i, j: sp.diff(Apot[j], X[i]) - sp.diff(Apot[i], X[j]))

msol = sp.solve(Dr.subs(r, rp), m)[0]
atH = lambda e: sp.simplify(e.subs(r, rp).subs(m, msol))
K = sp.Matrix([1, 0, 0, a*Xi/(rp**2 + a**2)])          # horizon generator, k = K
Klow = g*K
assert atH((K.T*g*K)[0]) == 0
gKr = atH(Klow[1])
lr = -1/gKr                                            # l^r, from g(k, l) = -1
lphi = sp.simplify(-lr*atH(g[1, 3])/atH(g[3, 3]))
l = sp.Matrix([0, lr, 0, lphi])                        # up to a multiple of K, which drops out below
# omega_phi = -eta^mu l^nu nabla_mu K_nu = (1/2) l^nu d_nu K_phi  (K Killing, d_phi = 0)
om = sp.simplify(sp.Rational(1, 2)*lr*sp.diff(Klow[3], r).subs(r, rp).subs(m, msol))
Eperp = atH((K.T*F*l)[0])
R02 = (rp**2 + a**2)/Xi
tox = lambda e: sp.simplify(e.subs(sp.sin(th)**2, 1 - x**2).subs(sp.cos(th), x))
# F_{x phi} = F_{theta phi} dtheta/dx = -F_{theta phi}/sin(theta)
Bperp = sp.simplify(atH(-F[2, 3]/sp.sin(th))/R02)
om, Eperp, Bperp = tox(om), tox(Eperp), tox(Bperp)

# closed forms; the data derived from the metric above must agree with them identically
E_cf = z*(rp**2 - a**2*x**2)/(rp**2 + a**2*x**2)**2
B_cf = -2*a*rp*z*x/(rp**2 + a**2*x**2)**2
om_cf = -a*(x - 1)*(x + 1)*(-Lam*a**4*rp**2*x**2 + Lam*a**2*rp**4*x**2 + Lam*a**2*rp**4 + 3*Lam*rp**6
        + 3*a**4*x**2 - 3*a**2*rp**2*x**2 - 3*a**2*rp**2 + 3*a**2*x**2*z**2 - 9*rp**4 + 3*rp**2*z**2) \
        / (2*rp*(Lam*a**2 + 3)*(a**2*x**2 + rp**2)**2)
for name, d, c in [('E_perp', Eperp, E_cf), ('B_perp', Bperp, B_cf), ('omega_phi', om, om_cf)]:
    diff = sp.simplify(sp.together(d - c))
    print(name, '- closed form =', diff)
    assert diff == 0

R0 = sp.sqrt(R02)
t = sp.symbols('t')
qE = z/(Xi*R0)
assert sp.simplify(sp.integrate(R0*E_cf, (x, -1, 1))/2 - qE) == 0
assert sp.simplify(sp.integrate(R0*B_cf, (x, -1, 1))) == 0          # no magnetic charge
psiE = -qE + sp.integrate((R0*E_cf).subs(x, t), (t, -1, x))
psiB = sp.integrate((R0*B_cf).subs(x, t), (t, -1, x))
JK = sp.integrate(om_cf, (x, -1, 1))/2
JEM = sp.integrate(sp.simplify(psiE*R0*B_cf - psiB*R0*E_cf), (x, -1, 1))/2
Jphys = 8*sp.pi*(a*msol/Xi**2)/(4*sp.pi*R02)
res = sp.simplify(JK + JEM + Jphys)
print('J_Komar + J_EM + 8 pi (a m/Xi^2)/A =', res)
assert res == 0
wrong = sp.simplify(JK - JEM + Jphys)
print('with the opposite relative sign the same combination is', 'nonzero' if wrong != 0 else 'zero')
assert wrong != 0

# ---------------- Part 2 ----------------
beta, ll, rh, LY = sp.symbols('beta l r_h L_Y', positive=True)
gam = 1/sp.sqrt(1 - beta**2)
kappa = sp.Rational(3, 2)*rh/ll**2                     # F'(r_h)/2 for F = r^2/l^2 - 2m/r
# ingoing coordinates: ds^2 = -F dv^2 + 2 dv dr + (r^2/l^2)(dX^2 + dY^2); K = d_v, K_mu = (-F, 1, 0, 0)
# omega(eta) = (1/2) l^r d_r K_mu eta^mu ... = kappa * eta^v  with l^r = -1 and eta = (L_Y/2pi) gam (d_Y + beta d_v)
om_eta = kappa*gam*beta*LY/(2*sp.pi)
# on the cut: q_{Y'Y'} = (r_h^2/l^2) gam^2, omega_{Y'} = kappa gam beta, R_Sigma = 0, div omega = 0, G(k,l) = Lambda = -3/l^2
om2 = (kappa*gam*beta)**2/((rh**2/ll**2)*gam**2)
L01 = sp.simplify(-om2 + 3/ll**2)
print('omega(eta) =', om_eta, '   L_0 1 =', sp.factor(L01))
assert sp.simplify(L01 - (3/ll**2)*(1 - sp.Rational(3, 4)*beta**2)) == 0
print('PASS')
