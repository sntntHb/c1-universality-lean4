# ORB-PHYS-68: Universality of Central Charge $c=1$ in Non-Solvable Coupled-Ising / Ashkin–Teller Models (Lean 4)

[![Verify Lean 4](https://github.com/sntntHb/c1-universality-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/c1-universality-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24760614.svg)](https://doi.org/10.5281/zenodo.24760614)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24760613.svg)](https://doi.org/10.5281/zenodo.24760613)
[![unsolved-science PR #4028](https://img.shields.io/badge/unsolved--science-PR%20%234028-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4028)

Complete rigorous proof and pure Lean 4 (`v4.36.0`) core formalization resolving OpenProblemBench problem **ORB-PHYS-68** (`ARXC-30110`): universality of the critical finite-size free-energy correction $c=1$, i.e. $\pi/(6\ell^2)$, in an explicit genuinely non-solvable symmetric coupled-Ising / Ashkin–Teller family across both signs of small coupling $0 < |\lambda| < \lambda_0$.

- **Full Paper (LaTeX):** [`paper/c1_universality.tex`](paper/c1_universality.tex)
- **Lean 4 Core Formalization:** [`C1Universality.lean`](C1Universality.lean) (731 lines, 315 verified declarations, zero external imports, zero `sorry`)
- **Python Verification Suite:** [`verify_all.py`](verify_all.py) (495 lines, pure Python stdlib, 5/5 suites passing)
- **Zenodo Archive:** Concept DOI [`10.5281/zenodo.24760613`](https://doi.org/10.5281/zenodo.24760613) | Version DOI (`v1.0.0`) [`10.5281/zenodo.24760614`](https://doi.org/10.5281/zenodo.24760614)
- **Unsolved Science Submission:** [`Okidoki9903/unsolved-science#4028`](https://github.com/Okidoki9903/unsolved-science/pull/4028)

## Explicit Non-Solvable Model & Main Theorem

Consider two identical nearest-neighbor Ising models $\sigma_x, \tau_x \in \{\pm 1\}$ on the periodic torus $\Lambda_{\ell,L} = (\mathbb{Z}/\ell\mathbb{Z}) \times (\mathbb{Z}/L\mathbb{Z})$ with $J > 0$ and the translation-invariant, finite-range, $D_4$-symmetric, copy-symmetric quartic interaction ($\kappa \in \mathbb{R} \setminus \{0\}$ fixed, e.g. $\kappa = 1/5$):

$$
H_\lambda(\sigma,\tau) = -J\sum_{x\in\Lambda_{\ell,L}}\sum_{j=0,1}\bigl(\sigma_x\sigma_{x+e_j}+\tau_x\tau_{x+e_j}\bigr) - \lambda V_\kappa(\sigma,\tau),
$$

$$
V_\kappa(\sigma,\tau) = \sum_{x\in\Lambda_{\ell,L}}\sum_{j=0,1}\sigma_x\sigma_{x+e_j}\tau_x\tau_{x+e_j} + \kappa\sum_{x\in\Lambda_{\ell,L}}\bigl(P_x(\sigma)+P_x(\tau)\bigr),
$$

where $P_x(\sigma) = \sigma_x\sigma_{x+e_0}\sigma_{x+e_1}\sigma_{x+e_0+e_1}$.

**Theorem.** There exist $\lambda_0 > 0$, $\theta \in (0,1)$, and a real-analytic critical curve $\beta_c : (-\lambda_0,\lambda_0) \to (0,\infty)$ with $\beta_c(0) = \frac{1}{2J}\mathrm{arcsinh}(1)$, implicitly characterized by $\lim_{h\to-\infty}\nu_h(\beta_c(\lambda),\lambda)=0$ on $\mathbb{Z}^2$, such that for every $0 < |\lambda| < \lambda_0$:

$$
\lim_{L\to\infty}\frac{1}{\ell L}\log Z_{\beta_c(\lambda),\lambda}(\Lambda_{\ell,L}) = f_\infty(\lambda) + \frac{\pi}{6\ell^2} + O(\ell^{-2-\theta}) \qquad (\ell\to\infty).
$$

Thus $c(\lambda) \equiv 1$ identically along the non-solvable critical line, even though the critical exponents vary continuously with $\lambda$.

## Proof Architecture

1. **Exact 16-Sector Dominance (Both $\lambda > 0$ and $\lambda < 0$):**
   - Exact $16$-sector spin-twist character inversion (`four_sector_inversion`, `two_copy_16sector_reconstruction`) preserves the contractible plaquettes $P_x(\sigma), P_x(\tau)$.
   - Local bond-splitting combined with Walsh–Hadamard convolution positivity (`WHFunc.wh_mul_nonneg`) proves $Z^{(A,A),(A,A)} \le \frac{5}{2} Z_{00}$ (`twoCopyAAAA_upper_bound`) and strict positive-definiteness of all four $1$-row transfer matrices $T_{a_1,a_2} \succ 0$, giving $Z^{(A,A),(A,A)} \ge \mathrm{Tr}(T_{PP,++}^L)$ (`twoCopyAAAA_lower_bound`) and equality of cylinder free energies for all $|\lambda| < \lambda_0$.
2. **Multiscale Fermionic RG & Elimination of $\log \ell$:**
   - Pauli exclusion makes the degree-4 Dirac subspace one-dimensional (`Grassmann.dirac_quartic_eq_majorana`, `Grassmann.deg4_unique_spanning`), enforcing emergent $U(1)$ symmetry, while $D_4$ rotation invariance keeps $v_{0,h}=v_{1,h}=v_h$.
   - Discrete Abel summation-by-parts (`abel_summation_by_parts`) converts logarithmic wavefunction sums across $h \in [h_\ell, 0]$ (and bulk $h < h_\ell$ tails) into prefix area differences, ruling out $\ell^{-2}\log\ell$ corrections completely.
3. **Non-Perturbative $c_{\mathrm{Lutt}}(\lambda_{\mathrm{ref}}) \equiv 1$ via Euclidean Luttinger Comparison:**
   - Matching $g_{-\infty}^{\mathrm{ns}}(\lambda) = g_{-\infty}^{\mathrm{Lutt}}(\lambda_{\mathrm{ref}}(\lambda))$ forces $\eta_{-\infty}^{\mathrm{ns}} = \eta_{-\infty}^{\mathrm{Lutt}}$ and gives an $O(|\lambda|\ell^{-2-\theta})$ free-energy difference.
   - Uniform analyticity $|c_{\mathrm{Lutt}}^{(N)}(\ell;\lambda_{\mathrm{ref}})| \le C$, the cylinder Closed Loop Theorem via `GQRat.propagator_partial_fraction`, the $SO(2)$ Schwinger shift (`GQRat.bubble_schwinger_shift`), and the constant product $\Pi_{+,\ell}^{(\infty)}(p)\Pi_{-,\ell}^{(\infty)}(p) \equiv \frac{1}{16\pi^2}$ (`GQRat.bubble_product_constant`) force every Taylor coefficient $a_m(\ell) \to 0$ ($m \ge 1$) via Poisson summation and conclude $c_{\mathrm{Lutt}}(\lambda_{\mathrm{ref}}) \equiv 1$ by Vitali's theorem.

## Verification

```bash
# Pure Lean 4 v4.36.0 core (0 external imports, 0 sorry, 315 declarations [PASS])
lean C1Universality.lean

# Pure-stdlib Python verification (5/5 suites exit 0)
python3 verify_all.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
