#!/usr/bin/env python3
"""
Self-contained verification and certification suite for:
  "A Universal Completely Positive Realization of Rank-One Selected Roots
   and Its Fock-Space Localization Threshold" (v6)

Check 6 provides exact rational (flint.fmpq_mat) and 50-digit Arb interval
certificates for the bundled witnesses W5 and N8 (including exact structural,
symmetry, conservation, and Z2-parity checks prior to reduced-discriminant
construction, zero-tolerance contraction, and Neumann-Rouché branch isolation).
Checks 1-5 and 7 are targeted numerical / Arb regression checks; all checks
raise VerificationError on failure (zero bare asserts).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

from fractions import Fraction
import json
import math
import sys
from pathlib import Path
import numpy as np
import flint


class VerificationError(RuntimeError):
    """Raised whenever any mathematical, structural, or numerical check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "witnesses_exact.json"
REV_WALL = 8.0 / (3.0 * math.pi)

# Exact printed manuscript Table 1 rational targets (asserted fail-closed directly in 50-digit Arb!)
PUBLISHED_TABLE_TARGETS = {
    "W5_rat": {
        "N": 5,
        "nE": 2,
        "D_hydro_exact": Fraction(25680625, 8450703),  # 3.038874...
        "gamma_min_lo": Fraction(1, 625) - Fraction(1, 10**12),
        "gamma_min_hi": Fraction(1, 625) + Fraction(1, 10**12),
        "R_disc_D_lb": Fraction(86571827, 10**8),      # 0.86571827
        "k_lo_D": Fraction(696416638, 10**10),         # 0.0696416638
        "k_hi_D": Fraction(696416652, 10**10),         # 0.0696416652
    },
    "N8_dyadic": {
        "N": 8,
        "nE": 3,
        "D_hydro_lo": Fraction(921184, 10**6),         # 0.921185...
        "D_hydro_hi": Fraction(921186, 10**6),
        "gamma_min_lo": Fraction(13151, 10**6),        # 0.013152...
        "gamma_min_hi": Fraction(13153, 10**6),
        "R_disc_D_lb": Fraction(86276767, 10**8),      # 0.86276767
        "k_lo_D": Fraction(1097349804, 10**10),        # 0.1097349804
        "k_hi_D": Fraction(1097349826, 10**10),        # 0.1097349826
    },
}


def load_exact_witness(name: str):
    """Load exact portable rational matrices (V_rat, H_rat, nE) from data/witnesses_exact.json."""
    raw = json.loads(DATA_PATH.read_text())[name]
    Vq = [[Fraction(p, q) for p, q in row] for row in raw["V_rat"]]
    Hq = [[Fraction(p, q) for p, q in row] for row in raw["H_rat"]]
    return Vq, Hq, int(raw["nE"])


def arb_from_frac(f: Fraction) -> flint.arb:
    return flint.arb(f.numerator) / flint.arb(f.denominator)


def directed_lower_float(x: flint.arb) -> float:
    """Return a binary64 float provably <= x.lower() (outward downward rounding)."""
    lo_arb = x.lower()
    f = float(lo_arb)
    while not bool((lo_arb - flint.arb(f)).lower() >= 0):
        f = math.nextafter(f, -math.inf)
    return f


def directed_upper_float(x: flint.arb) -> float:
    """Return a binary64 float provably >= x.upper() (outward upward rounding)."""
    hi_arb = x.upper()
    f = float(hi_arb)
    while not bool((flint.arb(f) - hi_arb).lower() >= 0):
        f = math.nextafter(f, math.inf)
    return f


def verify_exact_rational_contraction(name: str, Vq) -> str:
    """
    Certify ||V||_2 <= 1 with ZERO numerical tolerance via exact rational arithmetic (flint.fmpq_mat):
      - Case 1 (strict contraction, e.g. N8): exact rational Sylvester PD on I - V^T V
        (all leading principal minors strictly > 0 in Q).
      - Case 2 (boundary contraction, e.g. W5): exact rational diagonal PSD check on I - V^T V
        (off-diagonals == 0 and all diagonals >= 0 in Q).
    """
    N = len(Vq)
    V_q = _to_fmpq_mat(Vq)
    I_q = flint.fmpq_mat(N, N)
    for i in range(N):
        I_q[i, i] = flint.fmpq(1)
    M_q = I_q - V_q.transpose() * V_q

    # Check if strictly positive definite via exact rational leading principal minors
    all_pos = True
    for k_sub in range(1, N + 1):
        sub = flint.fmpq_mat([[M_q[i, j] for j in range(k_sub)] for i in range(k_sub)])
        if not (sub.det() > 0):
            all_pos = False
            break
    if all_pos:
        return "EXACT_Q_SYLVESTER_STRICT_PD"

    # Otherwise check exact rational diagonal PSD (covers boundary contractions like W5 where I - V^T V = diag(0,0,0,0,1))
    is_diag = all(M_q[i, j] == 0 for i in range(N) for j in range(N) if i != j)
    if is_diag and all(M_q[i, i] >= 0 for i in range(N)):
        return "EXACT_Q_DIAGONAL_PSD"

    raise VerificationError(f"{name}: exact rational contraction ||V||_2 <= 1 failed (I - V^T V not certified PSD)")


# ---------------------------------------------------------------------------
# Core Fock-space UCP dilation builders (Theorem A — full non-Hermitian support!)
# ---------------------------------------------------------------------------

def build_fock_ucp_truncated(H_perp: np.ndarray, T: np.ndarray, depth: int) -> np.ndarray:
    """
    Build exact depth-d truncation Phi_{H, d}(T) on F_{<=d}(K) for ANY bounded
    operator T (Hermitian OR non-Hermitian!), using independent creation vector
    b = T[1:, 0] and annihilation row c = T[0, 1:].
    """
    k = H_perp.shape[0]
    require(H_perp.shape == (k, k) and T.shape == (k + 1, k + 1), "shape mismatch in build_fock_ucp_truncated")
    evals, U = np.linalg.eigh(0.5 * (H_perp + H_perp.conj().T))
    require(float(np.min(evals)) >= 1.0 - 1e-12, f"H_perp not >= I: min eig = {float(np.min(evals))}")
    J = U @ np.diag(1.0 / np.sqrt(evals)) @ U.conj().T
    L = U @ np.diag(np.sqrt(np.maximum(0.0, 1.0 - 1.0 / evals))) @ U.conj().T

    a = T[0, 0]
    b = T[1:, 0]       # column vector (k,)
    c_row = T[0, 1:]   # independent row vector (k,)
    C_blk_in = T[1:, 1:]

    beta_R = J @ b
    beta_L = c_row @ J
    C_blk = J @ C_blk_in @ J + a * (L @ L)

    dims = [k ** n for n in range(depth + 1)]
    offsets = np.cumsum([0] + dims)
    tot = int(offsets[-1])
    is_real = np.isrealobj(H_perp) and np.isrealobj(T)
    T_hat = np.zeros((tot, tot), dtype=np.float64 if is_real else np.complex128)

    T_hat[0, 0] = a
    if depth >= 1:
        T_hat[1:1 + k, 0] = beta_R
        T_hat[0, 1:1 + k] = beta_L

    # Creation: xi (x) x -> xi (x) (L x) (x) beta_R  => (M_create)_{(i,j), r} = L_{i,r} * beta_R[j]
    M_create = np.einsum("ir,j->ijr", L, beta_R).reshape(k * k, k)
    # Annihilation: xi (x) y (x) z -> (beta_L . z) * (xi (x) L y) => (M_annih)_{r, (i,j)} = L_{r,i} * beta_L[j]
    M_annih = np.einsum("ri,j->rij", L, beta_L).reshape(k, k * k)

    for n in range(1, depth + 1):
        s_n, e_n = int(offsets[n]), int(offsets[n + 1])
        I_prev = np.eye(k ** (n - 1))
        T_hat[s_n:e_n, s_n:e_n] = np.kron(I_prev, C_blk)
        if n < depth:
            s_next, e_next = int(offsets[n + 1]), int(offsets[n + 2])
            T_hat[s_next:e_next, s_n:e_n] = np.kron(I_prev, M_create)
            T_hat[s_n:e_n, s_next:e_next] = np.kron(I_prev, M_annih)
    return T_hat


def build_stinespring_W(H_perp: np.ndarray, T: np.ndarray, depth: int):
    """Explicit Stinespring isometry W: F_{<=d}(K) -> F_{<=d+1}(K) (x) H."""
    k = H_perp.shape[0]
    evals, U = np.linalg.eigh(0.5 * (H_perp + H_perp.conj().T))
    require(float(np.min(evals)) >= 1.0 - 1e-12, "H_perp not >= I in Stinespring W")
    J = U @ np.diag(1.0 / np.sqrt(evals)) @ U.conj().T
    L = U @ np.diag(np.sqrt(np.maximum(0.0, 1.0 - 1.0 / evals))) @ U.conj().T

    dims_in = [k ** n for n in range(depth + 1)]
    off_in = np.cumsum([0] + dims_in)
    tot_in = int(off_in[-1])
    dims_out = [k ** n for n in range(depth + 2)]
    off_out = np.cumsum([0] + dims_out)
    tot_out = int(off_out[-1])

    W = np.zeros((tot_out * (k + 1), tot_in), dtype=np.complex128)
    W[0, 0] = 1.0
    for n in range(1, depth + 1):
        s_in = int(off_in[n])
        prev_dim = k ** (n - 1)
        s_prev = int(off_out[n - 1])
        s_cur = int(off_out[n])
        for p_idx in range(prev_dim):
            for r in range(k):
                col = s_in + p_idx * k + r
                for i in range(k):
                    W[(s_cur + p_idx * k + i) * (k + 1) + 0, col] += L[i, r]
                    W[(s_prev + p_idx) * (k + 1) + (1 + i), col] += J[i, r]

    iso_err = float(np.linalg.norm(W.conj().T @ W - np.eye(tot_in)))
    IT_W = np.zeros_like(W)
    for f_idx in range(tot_out):
        r0 = f_idx * (k + 1)
        IT_W[r0:r0 + k + 1, :] = T @ W[r0:r0 + k + 1, :]
    Phi_stine = W.conj().T @ IT_W
    return iso_err, Phi_stine


def build_fock_real_normal(V: np.ndarray, H: np.ndarray, depth: int):
    """Rescale H by gamma_min so Re(H_perp) >= I and build real normal Fock dilation."""
    N = V.shape[0]
    k = N - 1
    Hs_perp = 0.5 * (H[1:, 1:] + H[1:, 1:].T)
    B_perp = 0.5 * (H[1:, 1:] - H[1:, 1:].T)
    evals, U = np.linalg.eigh(Hs_perp)
    gam = float(np.min(evals))
    require(gam > 0.0, f"Non-coercive H: gamma_min={gam}")

    Hs_p = Hs_perp / gam
    B_p = B_perp / gam
    V_hat = build_fock_ucp_truncated(Hs_p, V, depth)

    J = U @ np.diag(1.0 / np.sqrt(evals / gam)) @ U.T
    H_blk = np.eye(k) + J @ B_p @ J
    dims = [k ** n for n in range(depth + 1)]
    offsets = np.cumsum([0] + dims)
    tot = int(offsets[-1])
    H_hat = np.zeros((tot, tot), dtype=np.float64)
    for n in range(1, depth + 1):
        s_n, e_n = int(offsets[n]), int(offsets[n + 1])
        H_hat[s_n:e_n, s_n:e_n] = np.kron(np.eye(k ** (n - 1)), H_blk)
    return V_hat, H_hat, gam


def selected_root_tube(S: np.ndarray, T: np.ndarray, w: complex) -> complex:
    """Unique C^- eigenvalue of S (wI - T)^{-1} in the forward causal tube."""
    require(w.imag > 0.0, f"w not in upper half-plane C^+: {w}")
    ev = np.linalg.eigvals(S @ np.linalg.inv(w * np.eye(S.shape[0]) - T))
    neg = [z for z in ev if z.imag < -1e-13]
    require(len(neg) == 1, f"Expected unique C^- selected root, got {len(neg)}: {ev}")
    return complex(neg[0])


def unpack_nonrev_z2(theta: np.ndarray, N: int, nE: int):
    """Exact MODE_NONREV_Z2 unpacker returning FP64 (V, H)."""
    nO = N - nE
    mE = nE - 1
    idx = 0
    X = theta[idx:idx + nE * nO].reshape(nE, nO); idx += nE * nO
    B = 2.0 * np.linalg.solve(np.eye(nO) + X.T @ X, X.T).T
    LE = np.zeros((mE, mE))
    for i in range(mE):
        for j in range(i + 1):
            v = float(theta[idx]); idx += 1
            if i == j:
                v = math.exp(max(-5.0, min(5.0, v)))
            LE[i, j] = v
    LO = np.zeros((nO, nO))
    for i in range(nO):
        for j in range(i + 1):
            v = float(theta[idx]); idx += 1
            if i == j:
                v = math.exp(max(-5.0, min(5.0, v)))
            LO[i, j] = v
    HE = (LE @ LE.T + 1e-8 * np.eye(mE)) if mE > 0 else np.zeros((0, 0))
    HO = LO @ LO.T + 1e-8 * np.eye(nO)
    for i in range(mE):
        for j in range(i + 1, mE):
            kv = float(theta[idx]); idx += 1
            HE[i, j] += kv; HE[j, i] -= kv
    for i in range(nO):
        for j in range(i + 1, nO):
            kv = float(theta[idx]); idx += 1
            HO[i, j] += kv; HO[j, i] -= kv
    V = np.zeros((N, N), dtype=np.float64)
    V[:nE, nE:] = B; V[nE:, :nE] = B.T
    H = np.zeros((N, N), dtype=np.float64)
    if mE > 0:
        H[1:nE, 1:nE] = HE
    H[nE:, nE:] = HO
    return V, H


def feshbach_series(V: np.ndarray, H: np.ndarray, M_f: int = 20):
    """Hydrodynamic diffusivity D_hydro = u^T H_full_perp^{-1} u and normalized Taylor series."""
    u = V[0, 1:]
    Hp = H[1:, 1:]
    Ap = np.linalg.inv(Hp)
    D = float(u @ (Ap @ u))
    require(D > 0.0 and math.isfinite(D), f"Invalid diffusion constant D={D}")
    Ap_s = Ap / D
    Vp = V[1:, 1:]
    vp = np.zeros((M_f + 1, V.shape[0] - 1))
    ell = np.zeros(M_f + 2)
    vp[1] = -(Ap_s @ u)
    ell[2] = -1.0
    for r in range(2, M_f):
        rhs = -(Vp @ vp[r - 1])
        for q in range(2, r):
            rhs += ell[q] * vp[r - q]
        vp[r] = Ap_s @ rhs
        ell[r + 1] = float(u @ vp[r])
    return D, ell


# ---------------------------------------------------------------------------
# Individual Verification Checks (1..7) — all accept overrides for end-to-end negative tests!
# ---------------------------------------------------------------------------

def check_1_stinespring_ucp_and_choi(H_perp_override=None, T_override=None, rng_seed: int = 20261218) -> dict:
    """Theorem A: Stinespring W^dag W = I, non-Hermitian matrix-unit match, FULL Choi CP, normality, (3+1)D tube."""
    rng = np.random.default_rng(rng_seed)
    k = 2
    if H_perp_override is not None:
        H_perp = np.array(H_perp_override, dtype=np.complex128)
    else:
        M0 = rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))
        H_perp = np.eye(k) + 0.6 * (M0 @ M0.conj().T)
    S = np.zeros((k + 1, k + 1), dtype=np.complex128)
    S[0, 0] = 1.0
    S[1:, 1:] = -(H_perp - np.eye(k))

    # 1a. Non-Hermitian complex matrix unit check (E_{01}, E_{10}, E_{02}) vs explicit Stinespring W
    max_nonherm_diff = 0.0
    for p in range(k + 1):
        for q in range(k + 1):
            E_pq = np.zeros((k + 1, k + 1), dtype=np.complex128)
            E_pq[p, q] = 1.0 + 0.5j if p != q else 1.0
            iso_e, P_st = build_stinespring_W(H_perp, E_pq, depth=2)
            P_jc = build_fock_ucp_truncated(H_perp, E_pq, depth=2)
            require(iso_e < 1e-13, f"Stinespring isometry failed: {iso_e}")
            max_nonherm_diff = max(max_nonherm_diff, float(np.linalg.norm(P_st - P_jc)))
    require(max_nonherm_diff < 1e-13, f"Non-Hermitian matrix-unit Stinespring mismatch: {max_nonherm_diff}")

    # 1b. FULL Choi Matrix Complete Positivity check (verify Hermiticity BEFORE eigvalsh!)
    d_cp = 2
    dim_f = sum(k ** n for n in range(d_cp + 1))
    choi = np.zeros(((k + 1) * dim_f, (k + 1) * dim_f), dtype=np.complex128)
    for p in range(k + 1):
        for q in range(k + 1):
            E_pq = np.zeros((k + 1, k + 1), dtype=np.complex128)
            E_pq[p, q] = 1.0
            blk = build_fock_ucp_truncated(H_perp, E_pq, d_cp)
            choi[p * dim_f:(p + 1) * dim_f, q * dim_f:(q + 1) * dim_f] = blk
    choi_herm_err = float(np.linalg.norm(choi - choi.conj().T, "fro"))
    require(choi_herm_err < 1e-13, f"Choi matrix not Hermitian: {choi_herm_err}")
    choi_min_eig = float(np.min(np.linalg.eigvalsh(choi)))
    require(choi_min_eig >= -1e-12, f"Choi matrix not PSD (CP failed): min_eig={choi_min_eig}")

    # 1c. (3+1)D causal tube identity at depth 7 (dim = 255), including near-boundary points
    A_blk = rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))
    A = np.zeros((k + 1, k + 1), dtype=np.complex128)
    A[1:, 1:] = 0.5 * (A_blk + A_blk.conj().T)
    if T_override is not None:
        A = np.array(T_override, dtype=np.complex128)

    Vs = []
    for _ in range(3):
        X = rng.normal(size=(k + 1, k + 1)) + 1j * rng.normal(size=(k + 1, k + 1))
        X = 0.5 * (X + X.conj().T)
        X /= (3.05 * float(np.linalg.norm(X, 2)))
        Vs.append(X)

    depth = 7
    A_hat = build_fock_ucp_truncated(H_perp, A, depth)
    V_hats = [build_fock_ucp_truncated(H_perp, Vj, depth) for Vj in Vs]
    a_vac_norm = float(np.linalg.norm(A_hat[:, 0]))
    H_hat = np.eye(A_hat.shape[0], dtype=np.complex128) + 1j * A_hat
    H_hat[0, 0] = 0.0
    Hp_hat = H_hat[1:, 1:]
    norm_err = float(np.linalg.norm(Hp_hat @ Hp_hat.conj().T - Hp_hat.conj().T @ Hp_hat, "fro"))
    require(a_vac_norm < 1e-14, f"A_hat Omega != 0: {a_vac_norm}")
    require(norm_err < 1e-13, f"H_hat_perp not normal: {norm_err}")

    max_dir_norm = 0.0
    for _ in range(20):
        n_vec = rng.normal(size=3)
        n_vec /= np.linalg.norm(n_vec)
        V_dir = sum(n_vec[j] * V_hats[j] for j in range(3))
        max_dir_norm = max(max_dir_norm, float(np.linalg.norm(V_dir, 2)))
    require(max_dir_norm <= 1.0 + 1e-12, f"Directional norm exceeded 1: {max_dir_norm}")

    max_tube_err = 0.0
    I_f = np.eye(A_hat.shape[0], dtype=np.complex128)
    for _ in range(20):
        k_vec = rng.normal(scale=0.6, size=3) + 1j * rng.normal(scale=0.35, size=3)
        im_k = float(np.linalg.norm(k_vec.imag))
        w = float(rng.normal(scale=0.8)) + 1j * (im_k + 0.8 + abs(float(rng.normal(scale=0.5))))
        T_k = A + sum(k_vec[j] * Vs[j] for j in range(3))
        T_hat_k = A_hat + sum(k_vec[j] * V_hats[j] for j in range(3))
        m_true = selected_root_tube(S, T_k, w)
        m_fock = complex(np.linalg.solve(w * I_f - T_hat_k, I_f[:, 0])[0])
        max_tube_err = max(max_tube_err, abs(m_fock - m_true))
    require(max_tube_err < 1e-11, f"(3+1)D tube error too large: {max_tube_err}")

    return {
        "max_nonherm_matrix_unit_diff": max_nonherm_diff,
        "choi_herm_err": choi_herm_err,
        "choi_min_eig": choi_min_eig,
        "a_vac_norm": a_vac_norm,
        "norm_err": norm_err,
        "max_dir_norm": max_dir_norm,
        "max_tube_err": max_tube_err,
    }


def check_2_finite_depth_moments_and_taylor(d_test: int = 3, max_hydro_order_check: int = 2) -> dict:
    """Theorem A: Exact noncommutative mixed moments j <= 2d+1 & O(k^{2d+2}) hydrodynamic Taylor on W5_rat."""
    H_perp = np.array([[1.4, 0.25], [0.25, 2.3]], dtype=np.float64)
    T1 = np.array([[0.2, 0.4, -0.3], [0.4, 0.5, 0.1], [-0.3, 0.1, -0.2]], dtype=np.float64)
    T2 = np.array([[-0.1, 0.2, 0.5], [0.2, -0.3, 0.4], [0.5, 0.4, 0.6]], dtype=np.float64)

    d_ref = max(d_test + 3, 6)
    Phi1_ref = build_fock_ucp_truncated(H_perp, T1, d_ref)
    Phi2_ref = build_fock_ucp_truncated(H_perp, T2, d_ref)
    Phi1_t = build_fock_ucp_truncated(H_perp, T1, d_test)
    Phi2_t = build_fock_ucp_truncated(H_perp, T2, d_test)

    max_match_err = 0.0
    v_ref = np.zeros(Phi1_ref.shape[0]); v_ref[0] = 1.0
    v_t = np.zeros(Phi1_t.shape[0]); v_t[0] = 1.0
    err_break = 0.0
    for j in range(1, 2 * d_test + 3):
        M_ref = Phi1_ref if (j % 2 == 1) else Phi2_ref
        M_t = Phi1_t if (j % 2 == 1) else Phi2_t
        v_ref = M_ref @ v_ref
        v_t = M_t @ v_t
        err = abs(float(v_ref[0] - v_t[0]))
        if j <= 2 * d_test + 1:
            max_match_err = max(max_match_err, err)
        else:
            err_break = err
    require(max_match_err < 1e-13, f"Mixed moment mismatch at j<={2*d_test+1}: {max_match_err}")
    require(err_break > 1e-8, f"Expected moment separation at j={2*d_test+2}, got {err_break}")

    # Check O(k^{2d+2}) hydrodynamic Taylor matching on exact rational W5 witness (loaded from JSON)
    Vq, Hq, _ = load_exact_witness("W5_rat")
    V5 = np.array([[float(x) for x in row] for row in Vq], dtype=np.float64)
    H5 = np.array([[float(x) for x in row] for row in Hq], dtype=np.float64)
    _, ell0 = feshbach_series(V5, H5, M_f=14)
    taylor_match = {}
    for d in range(1, max_hydro_order_check + 2):
        Vh, Hh, _ = build_fock_real_normal(V5, H5, d)
        _, elld = feshbach_series(Vh, Hh, M_f=14)
        err_in = max(abs(elld[r] - ell0[r]) / max(1.0, abs(ell0[r])) for r in range(2, 2 * d + 1, 2))
        err_out = abs(elld[2 * d + 2] - ell0[2 * d + 2]) / max(1.0, abs(ell0[2 * d + 2]))
        require(err_in < 1e-8, f"W5 d={d} Taylor mismatch at <=k^{2*d}: {err_in}")
        require(err_out > 10.0, f"W5 d={d} expected break at k^{2*d+2}: {err_out}")
        taylor_match[f"d{d}"] = {"max_rel_err_up_to_2d": err_in, "rel_err_at_2d_plus_2": err_out}

    return {
        "mixed_moment_max_err": max_match_err,
        "mixed_moment_sep_at_2d_plus_2": err_break,
        "hydro_taylor_w5": taylor_match,
    }


def check_3_rank2_obstruction(delta: float = 1.0) -> dict:
    """Theorem B: Exact rank-2 obstruction perturbative witness (delta > 0) and sharp delta = 0 endpoint."""
    require(delta > 0.0, f"Theorem B obstruction requires delta > 0, got {delta}")
    S = np.diag([1.0, 1.0, -delta])
    eps = 1e-4
    w = 2.0 + 3.0j
    q = 1.0 + delta
    C = np.array([1.0, 1.0], dtype=np.complex128)

    T1 = np.zeros((3, 3), dtype=np.complex128)
    T1[0, 0] = 0.0; T1[1, 1] = 1.0
    T1[2, :2] = eps * C; T1[:2, 2] = eps * C.conj()
    ev1 = [z for z in np.linalg.eigvals(S @ np.linalg.inv(w * np.eye(3) - T1)) if z.imag < 0]
    require(len(ev1) == 2, f"Expected 2 C^- roots for rank-2 S, got {len(ev1)}")
    qs1 = sorted([w - 1.0 / z for z in ev1], key=lambda z: z.real)
    s1_0 = (qs1[0] - 0.0) / (eps ** 2)
    s1_1 = (qs1[1] - 1.0) / (eps ** 2)
    exp0 = 1.0 / (q * w)
    exp1 = 1.0 / (q * w - delta)
    err1 = max(abs(s1_0 - exp0), abs(s1_1 - exp1))
    require(err1 < 1e-6, f"Rank-2 B1 perturbation mismatch: {err1}")
    # Verify distinct denominators for delta > 0
    denom_gap = abs(exp0 - exp1)
    require(denom_gap > 1e-6, f"Denominators collapsed: {denom_gap}")

    U_rot = np.array([[1.0, 1.0], [1.0, -1.0]]) / math.sqrt(2.0)
    B2 = U_rot @ np.diag([0.0, 1.0]) @ U_rot.T
    T2 = np.zeros((3, 3), dtype=np.complex128)
    T2[:2, :2] = B2
    T2[2, :2] = eps * C; T2[:2, 2] = eps * C.conj()
    ev2 = [z for z in np.linalg.eigvals(S @ np.linalg.inv(w * np.eye(3) - T2)) if z.imag < 0]
    require(len(ev2) == 2, f"Expected 2 C^- roots for B2, got {len(ev2)}")
    qs2 = sorted([w - 1.0 / z for z in ev2], key=lambda z: z.real)
    err2 = max(abs((qs2[0] - 0.0) / (eps ** 2) - 2.0 / (q * w)), abs((qs2[1] - 1.0) / (eps ** 2)))
    require(err2 < 1e-6, f"Rank-2 B2 perturbation mismatch: {err2}")

    # Sharp delta = 0 positive endpoint
    S0 = np.diag([1.0, 1.0, 0.0])
    ev0 = sorted([z for z in np.linalg.eigvals(S0 @ np.linalg.inv(w * np.eye(3) - T1)) if z.imag < -1e-12], key=lambda z: z.real)
    ev0_comp = sorted(np.linalg.eigvals(np.linalg.inv(w * np.eye(3) - T1)[:2, :2]), key=lambda z: z.real)
    err0 = max(abs(a - b) for a, b in zip(ev0, ev0_comp))
    require(err0 < 1e-14, f"delta=0 endpoint mismatch: {err0}")

    return {"err_B1": err1, "err_B2": err2, "denom_gap": denom_gap, "err_delta0_endpoint": err0}


def check_4_picard_and_tube_stability(det_sign: float = -1.0) -> dict:
    """Theorem C: Direct Picard-iterate identity G_Omega^(d) == F_w^(o d)((w-t_00)^(-1)),
    rank-1 tube determinant factorization, and geometric finite-depth convergence."""
    V = np.array([[0.0, 0.8, 0.0], [0.8, 0.0, 0.55], [0.0, 0.55, 0.0]], dtype=np.float64)
    H = np.array([[0.0, 0.0, 0.0], [0.0, 1.0, 0.5], [0.0, -0.5, 2.2]], dtype=np.float64)
    Hs_p = 0.5 * (H[1:, 1:] + H[1:, 1:].T)
    B_p = 0.5 * (H[1:, 1:] - H[1:, 1:].T)
    Delta = Hs_p - np.eye(2)

    # 4a. Direct Picard-iterate verification for d = 0..6 at a near-boundary tube point (margin = 0.12)
    k_pic = 0.40 + 0.18j
    w_pic = 0.35 + 0.30j  # Im(w) - |Im(k)| = 0.12 > 0
    T_k = -1j * np.block([[np.zeros((1, 1)), np.zeros((1, 2))], [np.zeros((2, 1)), B_p]]) + k_pic * V
    a_t = T_k[0, 0]; b_t = T_k[1:, 0]; c_t = T_k[0, 1:]; C_t = T_k[1:, 1:]

    def F_w(mu):
        lam = 1.0 / mu
        val = w_pic - a_t - complex(c_t @ np.linalg.solve(w_pic * np.eye(2) - C_t + lam * Delta, b_t))
        return 1.0 / val

    mu_pic = 1.0 / (w_pic - a_t)
    max_picard_err = 0.0
    for d in range(0, 7):
        T_hat_d = build_fock_ucp_truncated(Hs_p, T_k, d)
        G_d = complex(np.linalg.solve(w_pic * np.eye(T_hat_d.shape[0]) - T_hat_d, np.eye(T_hat_d.shape[0])[:, 0])[0])
        max_picard_err = max(max_picard_err, abs(G_d - mu_pic))
        mu_pic = F_w(mu_pic)
    require(max_picard_err < 1e-13, f"Picard-iterate identity failed: {max_picard_err}")

    # 4b. Finite-depth geometric convergence on |k_s| = 0.4188 (strictly inside tube)
    D0, _ = feshbach_series(V, H, M_f=16)
    Hs0 = D0 * H
    r_test = 0.4188
    ks_pts = [r_test * complex(math.cos(2 * math.pi * j / 32), math.sin(2 * math.pi * j / 32)) for j in range(32)]
    w_cur = 0.0j
    for j in range(1, 21):
        ev = np.linalg.eigvals(-(Hs0 + 1j * (r_test * j / 20) * V))
        w_cur = ev[int(np.argmin(np.abs(ev - w_cur)))]
    w_ref = []
    for ks in ks_pts:
        ev = np.linalg.eigvals(-(Hs0 + 1j * ks * V))
        w_cur = ev[int(np.argmin(np.abs(ev - w_cur)))]
        w_ref.append(w_cur)

    errs = []
    det_id_err = 0.0
    for d in range(1, 8):
        Vh, Hh, _ = build_fock_real_normal(V, H, d)
        Dd, _ = feshbach_series(Vh, Hh, M_f=16)
        Hsd = Dd * Hh
        max_e = 0.0
        for ks, wr in zip(ks_pts, w_ref):
            ev = np.linalg.eigvals(-(Hsd + 1j * ks * Vh))
            wd = ev[int(np.argmin(np.abs(ev - wr)))]
            max_e = max(max_e, abs(wd - wr))
        errs.append(max_e)

        if d == 3:
            k_c = 0.25 + 0.15j
            w_c = 0.3 + 0.65j
            n_d = Vh.shape[0]
            P = np.zeros((n_d, n_d), dtype=np.complex128); P[0, 0] = 1.0
            A_d = -1j * (Hh - (np.eye(n_d) - P))
            G_d = w_c * np.eye(n_d) - (A_d + k_c * Vh)
            lhs = np.linalg.det(G_d - 1j * P)
            F_d = 1.0 + det_sign * 1j * complex(np.linalg.solve(G_d, P[:, 0])[0])
            rhs = np.linalg.det(G_d) * F_d
            det_id_err = abs(lhs - rhs) / max(1.0, abs(lhs))

    require(errs[-1] < 1e-7 and all(errs[i + 1] < errs[i] for i in range(len(errs) - 1)), f"Tube convergence failed: {errs}")
    require(det_id_err < 1e-13, f"Rank-1 determinant identity failed: {det_id_err}")
    return {"max_picard_err_d0_to_6": max_picard_err, "depth_1_to_7_max_errs": errs, "rank1_det_identity_rel_err": det_id_err}


def check_5_theorem_d_analytic_weyl_ldu(h_list=(3, 4, 5, 10), weyl_w_shift: float = 0.0) -> dict:
    """Theorem D: 50-digit Arb analytic h > 2 separation, block-LDU, right Weyl sequence, & left-only adjoint Weyl witness."""
    flint.ctx.dps = 50
    arb_checks = {}
    for h_val in h_list:
        h = flint.arb(h_val)
        require(bool((h - 2).lower() > 0), f"Analytic localization transition requires h > 2, got h={h_val}")
        R_phys = (h - 1).sqrt()
        R_taylor = h / 2
        # Verify hydrodynamic root -h/2 + sqrt(h^2 - 4(h-1))/2 == -1 at k = sqrt(h-1) (requires h >= 2!)
        im_omega_at_kstar = -h / 2 + (h * h - 4 * (h - 1)).sqrt() / 2
        require(bool(abs(im_omega_at_kstar + 1).upper() < 1e-45), f"Hydro root != -i at h={h_val}")
        require(bool((R_taylor - R_phys).lower() > 0), f"Expected sqrt(h-1) < h/2 strictly for h={h_val}")
        ell_sq = (h - 1) / (R_phys * R_phys)
        require(bool(abs(ell_sq - 1).upper() < 1e-45), f"ell_R^2 != 1 at h={h_val}")
        arb_checks[f"h={h_val}"] = {
            "R_phys_lo": directed_lower_float(R_phys),
            "R_phys_hi": directed_upper_float(R_phys),
            "R_taylor": float(R_taylor.mid()),
            "gap_lo": directed_lower_float(R_taylor - R_phys),
        }

    # Right Weyl singular sequence on active 2x2 chain at h=4 (k_* = sqrt(3), w_* = 0)
    h_num = 4.0
    k_star = math.sqrt(h_num - 1.0)
    weyl_residuals = {}
    for N_trunc in [10, 40, 160, 640]:
        dim = N_trunc + 2
        V_hat = np.zeros((dim, dim), dtype=np.complex128)
        V_hat[0, 1] = V_hat[1, 0] = 1.0 / math.sqrt(h_num)
        c_hop = math.sqrt(1.0 - 1.0 / h_num) / math.sqrt(h_num)
        for n in range(1, dim - 1):
            V_hat[n, n + 1] = V_hat[n + 1, n] = c_hop
        P = np.zeros((dim, dim), dtype=np.complex128); P[0, 0] = 1.0
        Op = k_star * V_hat + 1j * P - weyl_w_shift * np.eye(dim)
        x_val = -1j / math.sqrt(h_num - 1.0)
        u_val = math.sqrt(h_num) * x_val
        p_val = math.sqrt(h_num - 1.0) * x_val
        psi = np.zeros(dim, dtype=np.complex128); psi[0] = 1.0
        for n in range(1, N_trunc + 1):
            psi[n] = (p_val ** (n - 1)) * u_val
        psi /= np.linalg.norm(psi)
        weyl_residuals[f"N={N_trunc}"] = float(np.linalg.norm(Op @ psi))
    require(weyl_residuals["N=640"] < 0.06 and weyl_residuals["N=640"] / weyl_residuals["N=10"] < 0.16,
            f"Weyl sequence failed O(N^(-1/2)) decay: {weyl_residuals}")

    # Left-only threshold witness (P1.1): ell_R = 1/3 < 1 (square-summable!), ell_L = 1 (adjoint Weyl sequence!)
    H_lo = np.array([[0.0, 0.0, 0.0], [0.0, 4.0, 3.0], [0.0, -3.0, 1.0]], dtype=np.float64)
    V_lo = np.array([[0.0, 2.0, 1.0], [2.0, 0.0, 0.0], [1.0, 0.0, 0.0]], dtype=np.float64) / math.sqrt(5.0)
    k_lo = 1j * math.sqrt(15.0)
    w_lo = 2j  # omega_h = 2i
    Delta_lo = np.diag([3.0, 0.0])
    M_lo = k_lo * V_lo - 1j * H_lo
    evR, vR = np.linalg.eig(M_lo)
    idxR = int(np.argmin(np.abs(evR - w_lo)))
    xR = vR[1:, idxR] / vR[0, idxR]
    evL, vL = np.linalg.eig(M_lo.conj().T)
    idxL = int(np.argmin(np.abs(evL - w_lo.conjugate())))
    xL = vL[1:, idxL] / vL[0, idxL]
    ell_R_lo = float(np.linalg.norm(np.sqrt(Delta_lo) @ xR))
    ell_L_lo = float(np.linalg.norm(np.sqrt(Delta_lo) @ xL))
    require(abs(ell_R_lo - 1.0 / 3.0) < 1e-12 and abs(ell_L_lo - 1.0) < 1e-12,
            f"Left-only threshold witness mismatch: ell_R={ell_R_lo}, ell_L={ell_L_lo}")

    # Operator Block-LDU Factorization Identity on interior levels 0..d-1
    V3 = np.array([[0.0, 0.8, 0.0], [0.8, 0.0, 0.55], [0.0, 0.55, 0.0]], dtype=np.float64)
    H3 = np.array([[0.0, 0.0, 0.0], [0.0, 1.0, 0.5], [0.0, -0.5, 2.2]], dtype=np.float64)
    k_pt = 0.35 + 0.10j
    ev3 = np.linalg.eigvals(k_pt * V3 - 1j * H3)
    w_pt = ev3[int(np.argmin(np.abs(ev3)))] + 1j
    d_ldu = 4
    Vh, Hh, _ = build_fock_real_normal(V3, H3, d_ldu)
    n_tot = Vh.shape[0]
    P_f = np.zeros((n_tot, n_tot), dtype=np.complex128); P_f[0, 0] = 1.0
    A_f = -1j * (Hh - (np.eye(n_tot) - P_f))
    LHS = w_pt * np.eye(n_tot) - (A_f + k_pt * Vh) - 1j * P_f

    Hs_p = 0.5 * (H3[1:, 1:] + H3[1:, 1:].T)
    B_p = 0.5 * (H3[1:, 1:] - H3[1:, 1:].T)
    evals_p, U_p = np.linalg.eigh(Hs_p)
    J = U_p @ np.diag(1.0 / np.sqrt(evals_p)) @ U_p.T
    L = U_p @ np.diag(np.sqrt(np.maximum(0.0, 1.0 - 1.0 / evals_p))) @ U_p.T
    Delta = Hs_p - np.eye(2)
    T_k = -1j * np.block([[np.zeros((1, 1)), np.zeros((1, 2))], [np.zeros((2, 1)), B_p]]) + k_pt * V3
    Q = w_pt * np.eye(2) - T_k[1:, 1:] + 1j * Delta
    G = J @ Q @ J
    u_ldu = np.linalg.solve(G, J @ T_k[1:, 0])
    v_dag = (T_k[0, 1:] @ J) @ np.linalg.inv(G)

    dims = [2 ** n for n in range(d_ldu + 1)]
    off = np.cumsum([0] + dims)
    D_G = np.zeros((n_tot, n_tot), dtype=np.complex128)
    C_u = np.zeros((n_tot, n_tot), dtype=np.complex128)
    C_v_dag = np.zeros((n_tot, n_tot), dtype=np.complex128)
    C_u[1:3, 0] = u_ldu
    C_v_dag[0, 1:3] = v_dag
    Mu = np.einsum("ir,j->ijr", L, u_ldu).reshape(4, 2)
    Mv_dag = np.einsum("ri,j->rij", L, v_dag).reshape(2, 4)
    for n in range(1, d_ldu + 1):
        s_n, e_n = int(off[n]), int(off[n + 1])
        D_G[s_n:e_n, s_n:e_n] = np.kron(np.eye(2 ** (n - 1)), G)
        if n < d_ldu:
            s_nx, e_nx = int(off[n + 1]), int(off[n + 2])
            C_u[s_nx:e_nx, s_n:e_n] = np.kron(np.eye(2 ** (n - 1)), Mu)
            C_v_dag[s_n:e_n, s_nx:e_nx] = np.kron(np.eye(2 ** (n - 1)), Mv_dag)
    RHS = (np.eye(n_tot) - C_v_dag) @ D_G @ (np.eye(n_tot) - C_u)
    n_int = int(off[d_ldu])
    ldu_err = float(np.linalg.norm(LHS[:n_int, :n_int] - RHS[:n_int, :n_int]))
    require(ldu_err < 1e-13, f"Block-LDU identity failed: {ldu_err}")

    return {
        "arb50_h_separation": arb_checks,
        "weyl_residuals_h4": weyl_residuals,
        "left_only_threshold_witness": {"ell_R": ell_R_lo, "ell_L": ell_L_lo},
        "block_ldu_interior_err": ldu_err,
    }


def _to_fmpq_mat(Mq):
    return flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in Mq])


def _lagrange_interp_fmpq(xs, ys):
    X = flint.fmpq_poly([0, 1])
    P = flint.fmpq_poly([0])
    n = len(xs)
    for i in range(n):
        L = flint.fmpq_poly([1])
        den = flint.fmpq(1)
        for j in range(n):
            if j != i:
                L = L * (X - xs[j])
                den = den * (xs[i] - xs[j])
        P = P + L * (ys[i] / den)
    return P


def _arb50_full_witness_certificate(
    name: str,
    Vq,
    Hq,
    nE: int,
    r_iso: float,
    targets: dict,
    n_seg: int = 16,
    seg_half_factor: str = "0.5001",
    n_w: int = 48,
    chord_scale: str = "1.0001",
) -> dict:
    """
    100% self-contained exact-rational + 50-digit Arb certificate for a Z2-parity witness (V, H):
      1. Exact rational contraction ||V||_2 <= 1 (ZERO tolerance!) via flint.fmpq_mat.
      2. Exact rational diffusivity D_hydro = u^T H_perp^{-1} u (full complement inverse).
      3. Exact characteristic discriminant Disc(t) via Lagrange interpolation over Q
         + extra-point check + 50-digit Arb complex_roots() checking EVERY root directly
         against exact rational target R_disc_D_lb (no midpoint sorting, outward directed rounding!).
      4. Wrapping-free 50-digit Arb Neumann-Rouché branch isolation on |z| = r_iso along the
         ENTIRE real segment s in [0, k_hi_D] (zero FP64 bisection or tracking!) + nonzero Schur minor.
      5. Direct 50-digit Arb sign verification at the exact printed rational endpoints k_lo_D and k_hi_D.
    """
    flint.ctx.dps = 50
    N = len(Vq)
    nO = N - nE

    # 0. EXACT RATIONAL STRUCTURAL, SYMMETRY, CONSERVATION, AND Z2-PARITY CHECKS (before reduced discriminant!)
    require(N >= 2 and 1 <= nE < N, f"{name}: invalid dimensions N={N}, nE={nE}")
    if "N" in targets:
        require(N == targets["N"], f"{name}: expected dimension N={targets['N']}, got {N}")
    if "nE" in targets:
        require(nE == targets["nE"], f"{name}: expected even sector nE={targets['nE']}, got {nE}")
    require(len(Hq) == N and all(len(row) == N for row in Vq) and all(len(row) == N for row in Hq),
            f"{name}: non-square or mismatched V/H dimensions")
    # Exact symmetry V == V^T over Q
    for i in range(N):
        for j in range(i + 1, N):
            require(Vq[i][j] == Vq[j][i], f"{name}: V not symmetric at ({i},{j}): {Vq[i][j]} != {Vq[j][i]}")
    # Exact conservation H e_0 == 0 and H^T e_0 == 0 over Q
    for j in range(N):
        require(Hq[0][j] == 0, f"{name}: H^T e_0 != 0 at (0,{j}): {Hq[0][j]}")
        require(Hq[j][0] == 0, f"{name}: H e_0 != 0 at ({j},0): {Hq[j][0]}")
    # Exact Z2 parity: P H P == H and P V P == -V with P = diag(+1_{nE}, -1_{nO}) over Q
    # (justifies the exact similarity det(H + i k V - z I) == det(B(k^2) - z I)!)
    for i in range(N):
        for j in range(N):
            same_sector = (i < nE) == (j < nE)
            if same_sector:
                require(Vq[i][j] == 0, f"{name}: Z2 parity violated in V at ({i},{j}): {Vq[i][j]} != 0")
            else:
                require(Hq[i][j] == 0, f"{name}: Z2 parity violated in H at ({i},{j}): {Hq[i][j]} != 0")

    # 1. Exact rational contraction ||V||_2 <= 1 (ZERO tolerance!)
    contraction_mode = verify_exact_rational_contraction(name, Vq)

    # 2. Exact rational D_hydro and 50-digit Arb coercivity gamma_min > 0
    V_a = flint.arb_mat([[arb_from_frac(x) for x in row] for row in Vq])
    H_a = flint.arb_mat([[arb_from_frac(x) for x in row] for row in Hq])
    Hp_q = _to_fmpq_mat([row[1:] for row in Hq[1:]])
    u_q = _to_fmpq_mat([[Vq[0][j]] for j in range(1, N)])
    D_q = (u_q.transpose() * Hp_q.solve(u_q))[0, 0]
    D_a = flint.arb(D_q.p) / flint.arb(D_q.q)
    require(bool(D_a.lower() > 0), f"{name}: D_hydro not positive")
    # Pin unscaled published D_hydro identity/enclosure (rejects rescaling H -> c*H)
    if "D_hydro_exact" in targets:
        d_exp = targets["D_hydro_exact"]
        require(Fraction(int(D_q.p), int(D_q.q)) == d_exp,
                f"{name}: exact D_hydro mismatch: got {D_q.p}/{D_q.q}, expected {d_exp}")
    if "D_hydro_lo" in targets and "D_hydro_hi" in targets:
        require(bool((D_a - arb_from_frac(targets["D_hydro_lo"])).lower() > 0)
                and bool((arb_from_frac(targets["D_hydro_hi"]) - D_a).lower() > 0),
                f"{name}: D_hydro {D_a} outside published enclosure")

    # Certify unique strictly separated minimum eigenvalue ball of Re(H_perp) directly in 50-digit Arb
    Hsym_c = flint.acb_mat([[flint.acb((H_a[i, j] + H_a[j, i]) / 2) for j in range(1, N)] for i in range(1, N)])
    gam_eigs = [ev.real for ev in Hsym_c.eig()]
    require(all(bool(g.lower() > 0) for g in gam_eigs), f"{name}: H not strictly coercive")
    strict_mins = [
        idx for idx, g in enumerate(gam_eigs)
        if all(bool((gam_eigs[j] - g).lower() > 0) for j in range(len(gam_eigs)) if j != idx)
    ]
    require(len(strict_mins) == 1, f"{name}: minimum coercivity ball not strictly separated in Arb: {gam_eigs}")
    gam_a = gam_eigs[strict_mins[0]]
    # Pin unscaled published gamma_min enclosure (rejects rescaling H -> c*H)
    if "gamma_min_lo" in targets and "gamma_min_hi" in targets:
        require(bool((gam_a - arb_from_frac(targets["gamma_min_lo"])).lower() > 0)
                and bool((arb_from_frac(targets["gamma_min_hi"]) - gam_a).lower() > 0),
                f"{name}: gamma_min {gam_a} outside published enclosure")
    scale_a = D_a * gam_a

    # 3. Exact rational discriminant Disc(t) and direct all-roots check against exact rational R_disc_D_lb
    degt = min(nE, nO)
    degD = (2 * N - 1) * degt
    ts = [flint.fmpq(j) for j in range(degD + 3)]
    discs = []
    for t_q in ts:
        t_f = Fraction(int(t_q.p), int(t_q.q))
        Bq = [[Hq[i][j] for j in range(N)] for i in range(N)]
        for i in range(nE):
            for j in range(nE, N):
                Bq[i][j] += -t_f * Vq[i][j]
        for i in range(nE, N):
            for j in range(nE):
                Bq[i][j] += Vq[i][j]
        discs.append(_to_fmpq_mat(Bq).charpoly().discriminant())
    P_disc = _lagrange_interp_fmpq(ts[:degD + 1], discs[:degD + 1])
    for idx_chk in range(degD + 1, degD + 3):
        require(P_disc(ts[idx_chk]) == discs[idx_chk], f"{name}: exact discriminant interpolation mismatch")
    roots = P_disc.numer().complex_roots()
    require(len(roots) > 0, f"{name}: discriminant has no roots")

    target_R_a = arb_from_frac(targets["R_disc_D_lb"])
    rev_wall_a = flint.arb(8) / (flint.arb(3) * flint.arb.pi())
    min_root_lb_f = math.inf
    for r, _ in roots:
        prod_a = abs(r).sqrt() * D_a
        require(bool((prod_a - rev_wall_a).lower() > 0),
                f"{name}: discriminant root product {prod_a} not strictly > 8/(3pi)")
        require(bool((prod_a - target_R_a).lower() > 0),
                f"{name}: discriminant root product {prod_a} below exact published target {targets['R_disc_D_lb']}")
        min_root_lb_f = min(min_root_lb_f, directed_lower_float(prod_a))

    # 4. Exact rational table endpoints k_lo_D, k_hi_D (ZERO FP64 bisection!)
    k_lo_frac = targets["k_lo_D"]
    k_hi_frac = targets["k_hi_D"]
    k_lo_a = arb_from_frac(k_lo_frac)
    k_hi_a = arb_from_frac(k_hi_frac)
    require(bool((k_hi_a - k_lo_a).lower() > 0), f"{name}: invalid crossing bracket")

    # Verify s = 0 eigenvalue count strictly inside |z| < r_iso in 50-digit Arb
    DH_c = flint.acb_mat([[flint.acb(D_a * H_a[i, j]) for j in range(N)] for i in range(N)])
    eigs0 = DH_c.eig()
    r_ball = flint.arb(r_iso)
    in_disc_0 = [q for q in range(N) if bool((r_ball - abs(eigs0[q])).lower() > 0)]
    out_disc_0 = [q for q in range(N) if bool((abs(eigs0[q]) - r_ball).lower() > 0)]
    require(len(in_disc_0) == 1 and len(out_disc_0) == N - 1,
            f"{name}: s=0 isolation on |z|={r_iso} failed: in={len(in_disc_0)}, out={len(out_disc_0)}")

    # Wrapping-free 50-digit Arb Neumann-Rouché covering |z| = r_iso x [0, k_hi_D]
    require(isinstance(n_w, int) and n_w >= 4, f"{name}: angular subdivision count n_w must be >= 4, got {n_w}")
    require(isinstance(n_seg, int) and n_seg >= 1, f"{name}: segment subdivision count n_seg must be >= 1, got {n_seg}")
    pi_a = flint.arb.pi()
    half_arc = pi_a / n_w
    # Chord from cell center to cell endpoint is 2 * r_iso * sin(half_arc / 2) = 2 * r_iso * sin(pi / (2*n_w))
    delta_z = 2 * r_ball * (pi_a / (2 * n_w)).sin() * flint.arb(chord_scale)
    require(bool(delta_z.lower() > 0), f"{name}: delta_z must be positive, got {delta_z}")
    z_mids = []
    th_edges = []
    for q in range(n_w):
        th_c = 2 * pi_a * q / n_w
        th_lo = th_c - half_arc
        th_hi = th_c + half_arc
        th_edges.append((th_lo, th_hi))
        th = flint.arb(th_c.mid(), directed_upper_float(half_arc * flint.arb("1.0001")))
        require(bool(th_lo in th and th_hi in th), f"{name}: angle ball {q} missed endpoint")
        zm = flint.acb(r_ball * th_c.cos(), r_ball * th_c.sin())
        # Independently verify delta_z bounds BOTH exact complex cell-endpoint chords |z(th_lo) - zm| and |z(th_hi) - zm|
        z_lo = flint.acb(r_ball * th_lo.cos(), r_ball * th_lo.sin())
        z_hi = flint.acb(r_ball * th_hi.cos(), r_ball * th_hi.sin())
        require(bool((delta_z - abs(z_lo - zm)).lower() >= 0 and (delta_z - abs(z_hi - zm)).lower() >= 0),
                f"{name}: delta_z={delta_z} failed to bound actual complex chord at angle cell {q}")
        z_mids.append(zm)
    require(len(z_mids) == n_w, f"{name}: incomplete angular cell list")
    # Verify cyclic closure of the angular cover over [0, 2*pi] (no gap between adjacent cells or wraparound)
    for q in range(n_w - 1):
        require(bool(abs(th_edges[q][1] - th_edges[q + 1][0]).upper() < 1e-40),
                f"{name}: angular cover discontinuity between cells {q} and {q+1}")
    require(bool(abs((th_edges[-1][1] - th_edges[0][0]) - 2 * pi_a).upper() < 1e-40),
            f"{name}: angular cover failed cyclic 2*pi closure")

    def acb_frob_ub(M_acb):
        acc = flint.arb(0)
        for ri in range(M_acb.nrows()):
            for ci in range(M_acb.ncols()):
                a_v = abs(M_acb[ri, ci])
                acc += a_v * a_v
        return acc.sqrt()

    V_c = flint.acb_mat([[flint.acb(V_a[ri, ci]) for ci in range(N)] for ri in range(N)])
    z_disc_ball = flint.acb(flint.arb(0, r_iso), flint.arb(0, r_iso))
    ds_a = k_hi_a / n_seg
    delta_s = ds_a * flint.arb(seg_half_factor)
    max_neumann_ub = 0.0
    min_minor_lo = math.inf
    for j in range(n_seg):
        s_left_a = flint.arb(j) * ds_a
        s_right_a = flint.arb(j + 1) * ds_a
        s_mid_a = (flint.arb(j) + flint.arb("0.5")) * ds_a
        s_ball = flint.arb(s_mid_a.mid(), directed_upper_float(delta_s))
        # Fail-closed coverage invariant: both exact segment endpoints must lie inside s_ball AND within delta_s of s_mid_a!
        require(bool(s_left_a in s_ball and s_right_a in s_ball),
                f"{name}: segment ball {j} missed exact endpoint [{s_left_a}, {s_right_a}]")
        require(bool((delta_s - abs(s_right_a - s_mid_a)).lower() >= 0
                     and (delta_s - abs(s_mid_a - s_left_a)).lower() >= 0),
                f"{name}: Neumann half-width delta_s failed to cover exact endpoints of segment {j}")
        is_ball = flint.acb(0, s_ball)
        M_sub = flint.acb_mat(N - 1, N - 1)
        for r_i in range(N - 1):
            for c_i in range(N - 1):
                val = flint.acb(D_a * H_a[r_i + 1, c_i + 1]) + is_ball * flint.acb(V_a[r_i + 1, c_i + 1])
                if r_i == c_i:
                    val -= z_disc_ball
                M_sub[r_i, c_i] = val
        minor_lo = directed_lower_float(abs(M_sub.det()))
        require(minor_lo > 0.0, f"{name}: Schur minor not certified nonzero at seg {j}: {minor_lo}")
        min_minor_lo = min(min_minor_lo, minor_lo)

        is_mid = flint.acb(0, s_mid_a)
        M_base = flint.acb_mat(N, N)
        for r_i in range(N):
            for c_i in range(N):
                M_base[r_i, c_i] = flint.acb(D_a * H_a[r_i, c_i]) + is_mid * flint.acb(V_a[r_i, c_i])
        for zm in z_mids:
            A_mid = flint.acb_mat(N, N)
            for r_i in range(N):
                for c_i in range(N):
                    A_mid[r_i, c_i] = M_base[r_i, c_i] - (zm if r_i == c_i else flint.acb(0))
            A_inv = A_mid.inv()
            nr_arb = acb_frob_ub(A_inv) * delta_z + acb_frob_ub(A_inv * V_c) * delta_s
            require(bool((flint.arb(1) - nr_arb).lower() > 0), f"{name}: Neumann-Rouché failed at seg {j}: {nr_arb}")
            max_neumann_ub = max(max_neumann_ub, directed_upper_float(nr_arb))

    require(math.isfinite(max_neumann_ub) and 0.0 < max_neumann_ub < 1.0,
            f"{name}: invalid final max_neumann_ub={max_neumann_ub}")
    require(math.isfinite(min_minor_lo) and min_minor_lo > 0.0,
            f"{name}: invalid final min_minor_lo={min_minor_lo}")

    # 5. Evaluate the UNIQUE Arb eigenvalue strictly inside |z| < r_iso at exact rational k_lo_D and k_hi_D
    def unique_hydro_margin_arb(s_a: flint.arb) -> flint.arb:
        M_c = flint.acb_mat(N, N)
        for r_i in range(N):
            for c_i in range(N):
                M_c[r_i, c_i] = flint.acb(D_a * H_a[r_i, c_i]) + flint.acb(0, s_a) * flint.acb(V_a[r_i, c_i])
        eigs = M_c.eig()
        inside = [e for e in eigs if bool((r_ball - abs(e)).lower() > 0)]
        require(len(inside) == 1, f"{name}: expected unique Arb eig in |z|<{r_iso}, got {len(inside)}")
        return flint.arb(1) - inside[0].real / scale_a

    m_lo = unique_hydro_margin_arb(k_lo_a)
    m_hi = unique_hydro_margin_arb(k_hi_a)
    require(bool(m_lo.lower() > 0), f"{name}: Arb lower endpoint margin not > 0: {m_lo}")
    require(bool(m_hi.upper() < 0), f"{name}: Arb upper endpoint margin not < 0: {m_hi}")

    return {
        "provenance": "EXACT_Q_CONTRACTION_DISC_AND_ARB50_ROUCHE_ISOLATED_CROSSING",
        "contraction_mode": contraction_mode,
        "D_hydro_mid": float(D_a.mid()),
        "gamma_min_directed_lb": directed_lower_float(gam_a),
        "R_disc_D_directed_lb": min_root_lb_f,
        "R_disc_D_target_exact": str(float(targets["R_disc_D_lb"])),
        "k_lo_D": float(k_lo_frac),
        "k_hi_D": float(k_hi_frac),
        "margin_lo_directed_lb": directed_lower_float(m_lo),
        "margin_hi_directed_ub": directed_upper_float(m_hi),
        "rouche_r_iso": r_iso,
        "rouche_max_neumann_ub": max_neumann_ub,
        "rouche_min_schur_minor_lo": min_minor_lo,
    }


def check_6_arb50_witness_certificates(
    w5_V_override=None, w5_H_override=None, n8_theta_override=None, targets_override=None
) -> dict:
    """Self-contained exact-rational + 50-digit Arb certificates for portable W5_rat and N8_dyadic."""
    tgts = targets_override if targets_override is not None else PUBLISHED_TABLE_TARGETS

    # Witness 1: Exact rational 5x5 witness (V_*, H_*) loaded from data/witnesses_exact.json
    V5q, H5q, nE5 = load_exact_witness("W5_rat")
    if w5_V_override is not None:
        V5q = w5_V_override
    if w5_H_override is not None:
        H5q = w5_H_override
    cert_w5 = _arb50_full_witness_certificate("W5_rat", V5q, H5q, nE5, r_iso=0.03, targets=tgts["W5_rat"], n_seg=24)

    # Witness 2: Exact portable dyadic-rational 8x8 witness loaded directly from data/witnesses_exact.json
    if n8_theta_override is not None:
        raw8 = json.loads(DATA_PATH.read_text())["N8_dyadic"]
        V8_fp, H8_fp = unpack_nonrev_z2(np.array(n8_theta_override, dtype=np.float64), int(raw8["N"]), int(raw8["nE"]))
        V8q = [[Fraction(float(V8_fp[i, j])) for j in range(8)] for i in range(8)]
        H8q = [[Fraction(float(H8_fp[i, j])) for j in range(8)] for i in range(8)]
        nE8 = int(raw8["nE"])
    else:
        V8q, H8q, nE8 = load_exact_witness("N8_dyadic")
    cert_n8 = _arb50_full_witness_certificate("N8_dyadic", V8q, H8q, nE8, r_iso=0.03, targets=tgts["N8_dyadic"], n_seg=48)

    return {"W5_rat": cert_w5, "N8_dyadic": cert_n8}


def check_7_arcsine_and_real_normal_structure(h_arcsine: float = 2.0) -> dict:
    """Exact h=2 arcsine law & real normal dilation structural identities on W5_rat and N8_dyadic."""
    H_perp = np.array([[h_arcsine]])
    V2 = np.array([[0.0, 1.0], [1.0, 0.0]])
    V_hat = build_fock_ucp_truncated(H_perp, V2, depth=40)
    w, k_val = 0.7 + 1.1j, 0.6
    m_fock = complex(np.linalg.solve(w * np.eye(V_hat.shape[0]) - k_val * V_hat, np.eye(V_hat.shape[0])[:, 0])[0])
    m_exact = 1.0 / np.sqrt(w * w - k_val * k_val)
    if m_exact.imag > 0:
        m_exact = -m_exact
    arcsine_err = abs(m_fock - m_exact)
    require(arcsine_err < 1e-14, f"h={h_arcsine} arcsine error too large: {arcsine_err}")

    # Real-normal dilation structural check on W5_rat and N8_dyadic (depth 2)
    Vq, Hq, _ = load_exact_witness("W5_rat")
    V5 = np.array([[float(x) for x in row] for row in Vq], dtype=np.float64)
    H5 = np.array([[float(x) for x in row] for row in Hq], dtype=np.float64)
    V8q, H8q, _ = load_exact_witness("N8_dyadic")
    V8 = np.array([[float(x) for x in row] for row in V8q], dtype=np.float64)
    H8 = np.array([[float(x) for x in row] for row in H8q], dtype=np.float64)

    struct = {}
    for label, Vm, Hm in [("W5_rat", V5, H5), ("N8_dyadic", V8, H8)]:
        D0, _ = feshbach_series(Vm, Hm, M_f=8)
        Vh, Hh, gam = build_fock_real_normal(Vm, Hm, depth=2)
        Hp = Hh[1:, 1:]
        norm_err = float(np.linalg.norm(Hp @ Hp.T - Hp.T @ Hp, "fro"))
        min_re = float(np.min(np.linalg.eigvalsh(0.5 * (Hp + Hp.T))))
        sv_hat = float(np.linalg.svd(Vh, compute_uv=False)[0])
        Dd, _ = feshbach_series(Vh, Hh, M_f=8)
        D_err = abs(Dd - D0 * gam)
        require(norm_err < 1e-10, f"{label} dilated H_perp not normal: {norm_err}")
        require(abs(min_re - 1.0) < 1e-12, f"{label} Re(H_hat_perp) != I: {min_re}")
        require(sv_hat <= 1.0 + 1e-12, f"{label} ||V_hat||_2 > 1: {sv_hat}")
        require(D_err < 1e-14, f"{label} D_hat != D0*gam: {D_err}")
        struct[label] = {"dim_d2": Vh.shape[0], "norm_err": norm_err, "sv_hat": sv_hat, "D_err": D_err}

    return {"arcsine_h2_err": arcsine_err, "witness_real_normal_d2": struct}


def run_all_checks() -> dict:
    return {
        "check_1_stinespring_ucp_choi": check_1_stinespring_ucp_and_choi(),
        "check_2_finite_depth_moments_taylor": check_2_finite_depth_moments_and_taylor(),
        "check_3_rank2_obstruction": check_3_rank2_obstruction(),
        "check_4_picard_and_tube_stability": check_4_picard_and_tube_stability(),
        "check_5_theorem_d_analytic_weyl_ldu": check_5_theorem_d_analytic_weyl_ldu(),
        "check_6_arb50_witness_certificates": check_6_arb50_witness_certificates(),
        "check_7_arcsine_real_normal_structure": check_7_arcsine_and_real_normal_structure(),
    }


def main() -> int:
    res = run_all_checks()
    print(json.dumps({"status": "ALL_7_CHECKS_PASS", "results": res}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
