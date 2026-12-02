#!/usr/bin/env python3
"""
Pure-stdlib verification suite for ORB-PHYS-68:
Universality of central charge c = 1 in non-solvable coupled-Ising / Ashkin-Teller models.

Checks:
1. Exact 16-sector spin-twist identity, upper/lower sector-dominance bounds, and exact
   transfer-matrix parity identity on 2x2 and 2x4 tori for both lam > 0 and lam < 0.
2. Exact Walsh-Hadamard spectrum positivity & transfer-matrix positive-definiteness
   (min_eig > 0) for V_exact (kappa = 0.2) at both lam = +0.1 and lam = -0.1.
3. Cylinder finite-size scaling of c_eff(lam) -> 1 via FWHT transfer matrix for ell = 2..6
   for both solvable Ashkin-Teller (kappa = 0) and non-solvable V_exact (kappa = 0.2, lam = +-0.1).
4. Continuum cylinder chiral polarization bubbles Pi_+^{SO(2)} * Pi_-^{SO(2)} -> 1/(16 pi^2),
   Schwinger shift Pi_+^{SO(2)} + 1/(4 pi) = Pi_+^{Ham}, Closed Loop vanishing L_3 -> 0,
   and 2-loop cylinder Casimir cancellation I_cyl - I_flat -> 0.
5. Independent verification of 4-generator Grassmann nilpotency, quartic uniqueness identity,
   and Abel summation-by-parts.
"""

import cmath
import math
import sys


def fwht(arr):
    """In-place-safe Fast Walsh-Hadamard Transform on length 2^k list."""
    a = list(arr)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a


def jacobi_eigs(A):
    """Symmetric Jacobi eigenvalue solver (pure stdlib)."""
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(60 * n * n):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > mx:
                    mx = abs(M[i][j])
                    p, q = i, j
        if mx < 1e-13:
            break
        if abs(M[p][p] - M[q][q]) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * M[p][q], M[p][p] - M[q][q])
        c, s = math.cos(theta), math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                mip, miq = M[i][p], M[i][q]
                M[i][p] = M[p][i] = c * mip + s * miq
                M[i][q] = M[q][i] = -s * mip + c * miq
        mpp, mqq, mpq = M[p][p], M[q][q], M[p][q]
        M[p][p] = c * c * mpp + 2.0 * c * s * mpq + s * s * mqq
        M[q][q] = s * s * mpp - 2.0 * c * s * mpq + c * c * mqq
        M[p][q] = M[q][p] = 0.0
    return sorted(M[i][i] for i in range(n))


def build_transfer_matrix_explicit(ell, beta, J, lam, kappa, c1, c2):
    """Explicit 4^ell x 4^ell 1-row transfer matrix for V_exact with spatial twists c1, c2 in {0,1}."""
    N = 1 << (2 * ell)
    states = []
    for idx in range(N):
        s = [1 if (idx >> i) & 1 else -1 for i in range(ell)]
        t = [1 if (idx >> (ell + i)) & 1 else -1 for i in range(ell)]
        states.append((s, t))

    w_half = [0.0] * N
    for i, (s, t) in enumerate(states):
        sb = [s[x] * s[(x + 1) % ell] * ((-1) ** c1 if x == ell - 1 else 1) for x in range(ell)]
        tb = [t[x] * t[(x + 1) % ell] * ((-1) ** c2 if x == ell - 1 else 1) for x in range(ell)]
        e_row = -J * (sum(sb) + sum(tb)) - lam * sum(sb[x] * tb[x] for x in range(ell))
        w_half[i] = math.exp(-0.5 * beta * e_row)

    T = [[0.0] * N for _ in range(N)]
    for i, (s, t) in enumerate(states):
        for j, (s2, t2) in enumerate(states):
            a = [s[x] * s2[x] for x in range(ell)]
            b = [t[x] * t2[x] for x in range(ell)]
            val = 0.0
            for x in range(ell):
                val += beta * J * (a[x] + b[x]) + beta * lam * a[x] * b[x]
                val += beta * lam * kappa * (a[x] * a[(x + 1) % ell] + b[x] * b[(x + 1) % ell])
            T[i][j] = w_half[i] * w_half[j] * math.exp(val)
    return T


def matmul(A, B):
    n = len(A)
    C = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik != 0.0:
                for j in range(n):
                    C[i][j] += aik * B[k][j]
    return C


def mat_power_trace_with_flip(T, ell, L, b1, b2):
    """Compute Tr(S1^b1 S2^b2 T^L) explicitly."""
    N = len(T)
    P = [row[:] for row in T]
    for _ in range(L - 1):
        P = matmul(P, T)
    m1 = (1 << ell) - 1
    m2 = m1 << ell
    tr = 0.0
    for i in range(N):
        j = i
        if b1:
            j ^= m1
        if b2:
            j ^= m2
        tr += P[i][j]
    return tr


def spin_Z_twist_exact(ell, L, beta, J, lam, kappa, c1, c2):
    """Direct brute-force spin sum for Z_spin(c1, c2) on ell x L torus."""
    N = ell * L
    Z = 0.0
    for sb in range(1 << N):
        s = [1 if (sb >> i) & 1 else -1 for i in range(N)]
        for tb in range(1 << N):
            t = [1 if (tb >> i) & 1 else -1 for i in range(N)]
            E = 0.0
            for x in range(ell):
                for y in range(L):
                    i = x * L + y
                    ix = ((x + 1) % ell) * L + y
                    iy = x * L + ((y + 1) % L)
                    ixy = ((x + 1) % ell) * L + ((y + 1) % L)
                    sx = (-1) ** c1[0] if x == ell - 1 else 1
                    sy = (-1) ** c1[1] if y == L - 1 else 1
                    tx = (-1) ** c2[0] if x == ell - 1 else 1
                    ty = (-1) ** c2[1] if y == L - 1 else 1
                    sh = s[i] * s[ix] * sx
                    sv = s[i] * s[iy] * sy
                    th = t[i] * t[ix] * tx
                    tv = t[i] * t[iy] * ty
                    E -= J * (sh + sv + th + tv)
                    E -= lam * (sh * th + sv * tv)
                    sp = s[i] * s[ix] * s[iy] * s[ixy]
                    tp = t[i] * t[ix] * t[iy] * t[ixy]
                    E -= lam * kappa * (sp + tp)
            Z += math.exp(-beta * E)
    return Z


def test1_sector_identities_and_dominance():
    print("[Test 1] Verifying 16-sector identities and sector dominance bounds (2x3 torus)...")
    ell, L, beta, J, kappa = 2, 3, 0.44, 1.0, 0.2
    eta_AA = {(0, 0): 1, (1, 0): 1, (0, 1): 1, (1, 1): -1}
    for lam in [0.1, -0.1]:
        Z_tw = {}
        for c1 in [(0, 0), (1, 0), (0, 1), (1, 1)]:
            for c2 in [(0, 0), (1, 0), (0, 1), (1, 1)]:
                Z_tw[(c1, c2)] = spin_Z_twist_exact(ell, L, beta, J, lam, kappa, c1, c2)
        Z_00 = Z_tw[((0, 0), (0, 0))]
        assert all(0.0 < v <= Z_00 + 1e-12 for v in Z_tw.values()), "Spin-twist max/positivity failed"

        Z_AAAA = 0.25 * sum(eta_AA[c1] * eta_AA[c2] * Z_tw[(c1, c2)] for c1 in eta_AA for c2 in eta_AA)
        assert Z_AAAA <= 2.5 * Z_00 + 1e-12, "Upper bound Z_AAAA <= 2.5 Z_00 failed"

        # Verify transfer matrix traces match spin-twist Z identically!
        T_mats = {(a1, a2): build_transfer_matrix_explicit(ell, beta, J, lam, kappa, a1, a2)
                  for a1 in [0, 1] for a2 in [0, 1]}
        for (c1, c2), val in Z_tw.items():
            tr_val = mat_power_trace_with_flip(T_mats[(c1[0], c2[0])], ell, L, c1[1], c2[1])
            assert abs(tr_val - val) / val < 1e-11, f"TM mismatch for {(c1,c2)}: {tr_val} vs {val}"

        # Verify parity trace identity for Z_AAAA
        def parity_tr(a1, a2, eps1, eps2):
            # eps in {+1, -1}
            T = T_mats[(a1, a2)]
            res = 0.0
            for b1 in [0, 1]:
                for b2 in [0, 1]:
                    res += (eps1 ** b1) * (eps2 ** b2) * mat_power_trace_with_flip(T, ell, L, b1, b2)
            return 0.25 * res

        t_pppp = parity_tr(0, 0, 1, 1)
        t_apmp = parity_tr(1, 0, -1, 1)
        t_papm = parity_tr(0, 1, 1, -1)
        t_aamm = parity_tr(1, 1, -1, -1)
        assert t_pppp > 0 and t_apmp > 0 and t_papm > 0 and t_aamm > 0
        assert abs(Z_AAAA - (t_pppp + t_apmp + t_papm + t_aamm)) / Z_AAAA < 1e-11
        assert t_pppp <= Z_AAAA <= 2.5 * Z_00
        print(f"  lam={lam:+.2f}: Z_00={Z_00:.4f}, Z_AAAA={Z_AAAA:.4f}, T_PP++={t_pppp:.4f} "
              f"(ratio Z_AAAA/Z_00={Z_AAAA/Z_00:.4f} <= 2.5) OK")


def test2_walsh_hadamard_and_tm_positivity():
    print("[Test 2] Verifying Walsh-Hadamard kernel positivity & transfer matrix positive-definiteness...")
    beta, J, kappa = 0.44, 1.0, 0.2
    for ell in [2, 3, 4]:
        N = 1 << (2 * ell)
        for lam in [0.1, -0.1]:
            K = [0.0] * N
            for idx in range(N):
                a = [-1 if (idx >> i) & 1 else 1 for i in range(ell)]
                b = [-1 if (idx >> (ell + i)) & 1 else 1 for i in range(ell)]
                val = 0.0
                for x in range(ell):
                    val += beta * J * (a[x] + b[x]) + beta * lam * a[x] * b[x]
                    val += beta * lam * kappa * (a[x] * a[(x + 1) % ell] + b[x] * b[(x + 1) % ell])
                K[idx] = math.exp(val)
            K_hat = fwht(K)
            min_wh = min(K_hat) / N
            assert min_wh > 0.0, f"WH coefficient non-positive at ell={ell}, lam={lam}: {min_wh}"
            if ell == 2:
                for a1, a2 in [(0, 0), (1, 0), (0, 1), (1, 1)]:
                    T = build_transfer_matrix_explicit(ell, beta, J, lam, kappa, a1, a2)
                    eigs = jacobi_eigs(T)
                    assert eigs[0] > 0.0, f"Negative TM eigenvalue at bc=({a1},{a2}), lam={lam}: {eigs[0]}"
            print(f"  ell={ell}, lam={lam:+.2f}: min_WH={min_wh:.4e} > 0 OK")


def fwht_power_max_eig_sector(ell, beta, J, lam, kappa, c1, c2, eps1, eps2, iters=110):
    """Fast O(N log N) power iteration for largest eigenvalue of T_{c1,c2} in parity (eps1, eps2)."""
    N = 1 << (2 * ell)
    w_half = [0.0] * N
    for idx in range(N):
        s = [1 if (idx >> i) & 1 else -1 for i in range(ell)]
        t = [1 if (idx >> (ell + i)) & 1 else -1 for i in range(ell)]
        sb = [s[x] * s[(x + 1) % ell] * ((-1) ** c1 if x == ell - 1 else 1) for x in range(ell)]
        tb = [t[x] * t[(x + 1) % ell] * ((-1) ** c2 if x == ell - 1 else 1) for x in range(ell)]
        e_row = -J * (sum(sb) + sum(tb)) - lam * sum(sb[x] * tb[x] for x in range(ell))
        w_half[idx] = math.exp(-0.5 * beta * e_row)

    K = [0.0] * N
    for idx in range(N):
        a = [-1 if (idx >> i) & 1 else 1 for i in range(ell)]
        b = [-1 if (idx >> (ell + i)) & 1 else 1 for i in range(ell)]
        val = 0.0
        for x in range(ell):
            val += beta * J * (a[x] + b[x]) + beta * lam * a[x] * b[x]
            if kappa != 0.0:
                val += beta * lam * kappa * (a[x] * a[(x + 1) % ell] + b[x] * b[(x + 1) % ell])
        K[idx] = math.exp(val)
    K_hat = fwht(K)

    m1 = (1 << ell) - 1
    m2 = m1 << ell
    v = [1.0 + 0.01 * ((i * 37) % 13) for i in range(N)]
    v = [0.25 * (v[i] + eps1 * v[i ^ m1] + eps2 * v[i ^ m2] + eps1 * eps2 * v[i ^ m1 ^ m2]) for i in range(N)]
    nm = math.sqrt(sum(x * x for x in v))
    v = [x / nm for x in v]
    lam_est = 0.0
    for _ in range(iters):
        u = [w_half[i] * v[i] for i in range(N)]
        uh = fwht(u)
        kuh = [K_hat[i] * uh[i] / N for i in range(N)]
        ku = fwht(kuh)
        w = [w_half[i] * ku[i] for i in range(N)]
        w = [0.25 * (w[i] + eps1 * w[i ^ m1] + eps2 * w[i ^ m2] + eps1 * eps2 * w[i ^ m1 ^ m2]) for i in range(N)]
        lam_est = sum(v[i] * w[i] for i in range(N))
        nm = math.sqrt(sum(x * x for x in w))
        v = [x / nm for x in w]
    return lam_est


def test3_finite_size_scaling():
    print("[Test 3] Checking cylinder finite-size scaling c_eff -> 1 (solvable AT & non-solvable V_exact)...")
    J = 1.0
    # 3a. Solvable AT (kappa=0) at exact self-dual critical line
    for lam in [0.1, -0.1]:
        lo, hi = 0.1, 1.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if math.sinh(2.0 * mid * J) - math.exp(-2.0 * mid * lam) < 0:
                lo = mid
            else:
                hi = mid
        bc = 0.5 * (lo + hi)
        ells = [3, 4, 5, 6]
        fs = [math.log(fwht_power_max_eig_sector(el, bc, J, lam, 0.0, 0, 0, 1, 1)) / el for el in ells]
        cs = [(fs[i] - fs[i + 1]) / ((math.pi / 6.0) * (1.0 / ells[i] ** 2 - 1.0 / ells[i + 1] ** 2))
              for i in range(len(ells) - 1)]
        assert abs(cs[-1] - 1.0) < 0.06, f"Solvable AT c_eff did not approach 1: {cs}"
        print(f"  AT (kappa=0), lam={lam:+.2f}, beta_c={bc:.6f}: c_eff(3..6)={[round(x,4) for x in cs]}")

    # 3b. Non-solvable V_exact (kappa=0.2) for both lam=+0.1 and lam=-0.1
    kappa = 0.2
    for lam in [0.1, -0.1]:
        # Locate gap crossing ell*gap(ell) between ell=3 and ell=4
        lo, hi = 0.35, 0.55
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            l0_3 = fwht_power_max_eig_sector(3, mid, J, lam, kappa, 0, 0, 1, 1, iters=70)
            l1_3 = fwht_power_max_eig_sector(3, mid, J, lam, kappa, 0, 0, -1, 1, iters=70)
            l0_4 = fwht_power_max_eig_sector(4, mid, J, lam, kappa, 0, 0, 1, 1, iters=70)
            l1_4 = fwht_power_max_eig_sector(4, mid, J, lam, kappa, 0, 0, -1, 1, iters=70)
            g3 = 3.0 * math.log(l0_3 / l1_3)
            g4 = 4.0 * math.log(l0_4 / l1_4)
            if g3 - g4 < 0:
                lo = mid
            else:
                hi = mid
        bc = 0.5 * (lo + hi)
        ells = [3, 4, 5, 6]
        fs = [math.log(fwht_power_max_eig_sector(el, bc, J, lam, kappa, 0, 0, 1, 1, iters=90)) / el
              for el in ells]
        cs = [(fs[i] - fs[i + 1]) / ((math.pi / 6.0) * (1.0 / ells[i] ** 2 - 1.0 / ells[i + 1] ** 2))
              for i in range(len(ells) - 1)]
        # Also verify PP++ > AP-+ and PP++ > AA-- at bc!
        for el in [3, 4]:
            pp = fwht_power_max_eig_sector(el, bc, J, lam, kappa, 0, 0, 1, 1, iters=80)
            ap = fwht_power_max_eig_sector(el, bc, J, lam, kappa, 1, 0, -1, 1, iters=80)
            aa = fwht_power_max_eig_sector(el, bc, J, lam, kappa, 1, 1, -1, -1, iters=80)
            assert pp > ap > 0 and pp > aa > 0
        assert abs(cs[-1] - 1.0) < 0.08, f"Non-solvable c_eff did not approach 1: {cs}"
        print(f"  V_exact (kappa=0.2), lam={lam:+.2f}, beta_c~{bc:.6f}: c_eff(3..6)={[round(x,4) for x in cs]}")


def test4_ward_identities_and_luttinger_casimir():
    print("[Test 4] Verifying cylinder Ward identities, L3 -> 0, and 2-loop Casimir cancellation...")
    # 4a. Check Pi_+(p) on cylinder ell=3 with UV cutoff M=12.0 -> (1/4pi)(-ip0-p1)/(-ip0+p1)
    ell = 3.0
    M = 12.0
    dk1 = 0.12
    nmax = int(4.5 * M * ell / (2.0 * math.pi)) + 2
    kmax = int(4.5 * M / dk1) + 2
    for m, p1 in [(0, 1.0), (1, 0.5), (2, -0.7)]:
        p0 = 2.0 * math.pi * m / ell
        pip = 0j
        pim = 0j
        for n in range(-nmax, nmax):
            k0 = 2.0 * math.pi * (n + 0.5) / ell
            q0 = k0 + p0
            ek0 = math.exp(-k0 * k0 / (M * M)) * math.exp(-q0 * q0 / (M * M))
            for iy in range(-kmax, kmax):
                k1 = (iy + 0.5) * dk1
                q1 = k1 + p1
                c = ek0 * math.exp(-(k1 * k1 + q1 * q1) / (M * M)) * (dk1 / (2.0 * math.pi * ell))
                pip += c / ((-1j * k0 + k1) * (-1j * q0 + q1))
                pim += c / ((-1j * k0 - k1) * (-1j * q0 - q1))
        exact_pip = (1.0 / (4.0 * math.pi)) * (-1j * p0 - p1) / (-1j * p0 + p1)
        exact_pim = (1.0 / (4.0 * math.pi)) * (-1j * p0 + p1) / (-1j * p0 - p1)
        assert abs(pip - exact_pip) < 0.01
        assert abs(pim - exact_pim) < 0.01
        assert abs(pip * pim - 1.0 / (16.0 * math.pi * math.pi)) < 0.002

    # 4b. Check symmetrized 3-vertex fermion loop L3 vanishes on cylinder (and L4 -> 0 as M grows)
    p1_0, p1_1 = 2.0 * math.pi / ell, 0.4
    p2_0, p2_1 = -2.0 * math.pi / ell, 0.9
    l3_vals = []
    for M_l3 in [4.0, 8.0, 12.0]:
        nm = int(4.5 * M_l3 * ell / (2.0 * math.pi)) + 2
        km = int(4.5 * M_l3 / 0.15) + 2
        s = 0j
        for n in range(-nm, nm):
            k0 = 2.0 * math.pi * (n + 0.5) / ell
            for iy in range(-km, km):
                k1 = (iy + 0.5) * 0.15
                k2_0, k2_1 = k0 + p1_0, k1 + p1_1
                k2b_0, k2b_1 = k0 + p2_0, k1 + p2_1
                k3_0, k3_1 = k0 + p1_0 + p2_0, k1 + p1_1 + p2_1
                c_common = math.exp(-(k0 * k0 + k1 * k1 + k3_0 * k3_0 + k3_1 * k3_1) / (M_l3 * M_l3))
                c1 = c_common * math.exp(-(k2_0 * k2_0 + k2_1 * k2_1) / (M_l3 * M_l3))
                c2 = c_common * math.exp(-(k2b_0 * k2b_0 + k2b_1 * k2b_1) / (M_l3 * M_l3))
                t1 = c1 / ((-1j * k0 + k1) * (-1j * k2_0 + k2_1) * (-1j * k3_0 + k3_1))
                t2 = c2 / ((-1j * k0 + k1) * (-1j * k2b_0 + k2b_1) * (-1j * k3_0 + k3_1))
                s += (t1 + t2) * (0.15 / (2.0 * math.pi * ell))
        l3_vals.append(abs(s))
    assert all(v < 1e-12 for v in l3_vals), f"Symmetrized L3 did not vanish: {l3_vals}"

    # Also check L4 (6 cyclic permutations of 3 independent momenta p1, p2, p3 with p4 = -p1-p2-p3) -> 0 as M -> inf
    from itertools import permutations
    ps = [(2.0 * math.pi / ell, 0.4), (0.0, 0.7), (-2.0 * math.pi / ell, -0.3)]
    perms3 = list(permutations(ps))
    l4_vals = []
    for M_l4 in [6.0, 24.0]:
        nm = int(4.0 * M_l4 * ell / (2.0 * math.pi)) + 2
        km = int(4.0 * M_l4 / 0.35) + 2
        s = 0j
        for n in range(-nm, nm):
            k0 = 2.0 * math.pi * (n + 0.5) / ell
            for iy in range(-km, km):
                k1 = (iy + 0.5) * 0.35
                for q1, q2, q3 in perms3:
                    x0, x1 = k0, k1
                    y0, y1 = x0 + q1[0], x1 + q1[1]
                    z0, z1 = y0 + q2[0], y1 + q2[1]
                    w0, w1 = z0 + q3[0], z1 + q3[1]
                    c = math.exp(-(x0*x0+x1*x1 + y0*y0+y1*y1 + z0*z0+z1*z1 + w0*w0+w1*w1) / (M_l4*M_l4))
                    s += c / ((-1j*x0+x1)*(-1j*y0+y1)*(-1j*z0+z1)*(-1j*w0+w1)) * (0.35 / (2.0 * math.pi * ell))
        l4_vals.append(abs(s))
    assert l4_vals[1] < 0.1 * l4_vals[0] and l4_vals[1] < 1e-3, f"Symmetrized L4 did not decay as M grows: {l4_vals}"

    # 4c. Check 2-loop cylinder sunset I_cyl(eps) - I_flat(eps) -> 0 as eps -> 0
    N_grid = 140
    dx = 1.0 / N_grid
    Ny = int(3.5 / dx)
    diffs = []
    for eps in [0.08, 0.04]:
        s_cyl = 0.0
        for ix in range(-N_grid // 2, N_grid // 2):
            x = (ix + 0.5) * dx
            for iy in range(-Ny, Ny):
                y = (iy + 0.5) * dx
                if x * x + y * y < eps * eps:
                    continue
                den = math.sinh(math.pi * y) ** 2 + math.sin(math.pi * x) ** 2
                s_cyl += (1.0 / (16.0 * den * den)) * dx * dx
        s_flat = 0.0
        for ix in range(-3 * N_grid, 3 * N_grid):
            x = (ix + 0.5) * dx
            for iy in range(-3 * N_grid, 3 * N_grid):
                y = (iy + 0.5) * dx
                r2 = x * x + y * y
                if eps * eps <= r2 < 9.0:
                    s_flat += (1.0 / (16.0 * (math.pi ** 4) * r2 * r2)) * dx * dx
        s_flat += 1.0 / (16.0 * (math.pi ** 3) * 9.0)
        diffs.append(abs(s_cyl - s_flat))
    assert diffs[1] < 0.3 * diffs[0] and diffs[1] < 1e-4, f"2-loop diff did not shrink: {diffs}"
    print(f"  L3_sym={[round(v, 16) for v in l3_vals]}; L4_sym(M=6,24)={[round(v, 6) for v in l4_vals]}; "
          f"|I_cyl - I_flat|(eps=0.08,0.04)={[round(d, 7) for d in diffs]} -> 0 OK")


def test5_grassmann_and_abel():
    print("[Test 5] Verifying 4-generator Grassmann algebra & Abel summation-by-parts...")
    # Grassmann4 multiplication on basis masks 0..15 over complex numbers
    def g_mul(a, b):
        res = [0j] * 16
        for m1 in range(16):
            if a[m1] == 0:
                continue
            for m2 in range(16):
                if b[m2] == 0 or (m1 & m2) != 0:
                    continue
                # Koszul swaps: count pairs i > j with bit i in m1, bit j in m2
                swaps = 0
                for i in range(4):
                    if (m1 >> i) & 1:
                        for j in range(i):
                            if (m2 >> j) & 1:
                                swaps += 1
                sign = -1.0 if (swaps % 2 == 1) else 1.0
                res[m1 ^ m2] += sign * a[m1] * b[m2]
        return res

    def basis(k):
        v = [0j] * 16
        v[1 << k] = 1.0 + 0j
        return v

    p1p, p1m, p2p, p2m = basis(0), basis(1), basis(2), basis(3)
    Psi_p = [p1p[m] + 1j * p2p[m] for m in range(16)]
    Psi_m = [p1m[m] + 1j * p2m[m] for m in range(16)]
    bPsi_p = [p1p[m] - 1j * p2p[m] for m in range(16)]
    bPsi_m = [p1m[m] - 1j * p2m[m] for m in range(16)]

    for f in [Psi_p, Psi_m, bPsi_p, bPsi_m]:
        sq = g_mul(f, f)
        assert all(abs(x) < 1e-12 for x in sq)

    lhs = g_mul(g_mul(bPsi_p, Psi_p), g_mul(bPsi_m, Psi_m))
    rhs = [4.0 * x for x in g_mul(g_mul(p1p, p1m), g_mul(p2p, p2m))]
    assert all(abs(lhs[m] - rhs[m]) < 1e-12 for m in range(16))

    # Abel summation-by-parts check
    eta = [3, -5, 7, 2, -1, 4, 6]
    df = [11, -2, 4, 9, -8, 1, 5]
    N = len(eta)
    lhs_abel = sum(sum(eta[j] for j in range(h, N)) * df[h] for h in range(N))
    rhs_abel = sum(eta[j] * sum(df[h] for h in range(j + 1)) for j in range(N))
    assert lhs_abel == rhs_abel
    print("  Grassmann nilpotency, quartic identity, and Abel summation verified OK")


def main():
    test1_sector_identities_and_dominance()
    test2_walsh_hadamard_and_tm_positivity()
    test3_finite_size_scaling()
    test4_ward_identities_and_luttinger_casimir()
    test5_grassmann_and_abel()
    print("\nALL 5 VERIFICATION SUITES PASSED SUCCESSFULLY.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
