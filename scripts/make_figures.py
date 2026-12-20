#!/usr/bin/env python3
"""
Generate 3 publication-grade vector PDF figures + assets/overview.png for:
  full-fock-ucp-causal-dilation-v6
All curves and bars are computed live from scripts/verify.py (zero hardcoded data arrays).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
os.environ.setdefault("MPLBACKEND", "Agg")

import json
import math
import sys
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as V

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
ASSET_DIR = ROOT / "assets"
FIG_DIR.mkdir(parents=True, exist_ok=True)
ASSET_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.3,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "savefig.bbox": "tight",
})


def make_fig1():
    """Fig 1: Theorem C Picard geometric convergence (d=1..7) & Theorem D Weyl O(N^{-1/2}) decay."""
    c4 = V.check_4_picard_and_tube_stability()
    errs = c4["depth_1_to_7_max_errs"]
    depths = np.arange(1, len(errs) + 1)

    h_num = 4.0
    k_star = math.sqrt(h_num - 1.0)
    Ns = [5, 10, 20, 40, 80, 160, 320, 640]
    res_on, res_off = [], []
    for N_t in Ns:
        dim = N_t + 2
        Vh = np.zeros((dim, dim), dtype=np.complex128)
        Vh[0, 1] = Vh[1, 0] = 0.5
        for n in range(1, dim - 1):
            Vh[n, n + 1] = Vh[n + 1, n] = math.sqrt(3.0) / 4.0
        P = np.zeros((dim, dim), dtype=np.complex128); P[0, 0] = 1.0
        psi = np.zeros(dim, dtype=np.complex128); psi[0] = 1.0
        for n in range(1, N_t + 1):
            psi[n] = ((-1j) ** (n - 1)) * (-2j / math.sqrt(3.0))
        psi /= np.linalg.norm(psi)
        res_on.append(float(np.linalg.norm((k_star * Vh + 1j * P) @ psi)))
        res_off.append(float(np.linalg.norm((k_star * Vh + 1j * P - 0.5 * np.eye(dim)) @ psi)))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.2))
    ax1.semilogy(depths, errs, "o-", color="#1b4f72", lw=1.8, ms=5.5, label=r"Max over 32 angles ($|k_s|=0.4188$)")
    rate = (errs[-1] / errs[1]) ** (1.0 / 5.0)
    ax1.semilogy(depths, errs[1] * (rate ** (depths - 2)), "--", color="#c0392b", lw=1.2, label=rf"Geometric rate $\propto ({rate:.3f})^d$")
    ax1.set_xlabel(r"Fock truncation depth $d$")
    ax1.set_ylabel(r"Max eigenvalue error")
    ax1.set_title(r"(a) Theorem C: Tube Picard Convergence ($3\times 3$)")
    ax1.legend(loc="upper right", frameon=True)

    ax2.loglog(Ns, res_on, "s-", color="#117864", lw=1.8, ms=5.5, label=r"On $\sigma_{\mathrm{ess}}$ ($\omega_*=-i$, $\ell_R=1$)")
    ax2.loglog(Ns, res_off, "^--", color="#7f8c8d", lw=1.3, ms=5.0, label=r"Off-resonance ($\omega=-i+0.5$)")
    ax2.loglog(Ns, 1.06 / np.sqrt(Ns), ":", color="#c0392b", lw=1.4, label=r"Asymptotic $C N^{-1/2}$")
    ax2.set_xlabel(r"Weyl truncation length $N$")
    ax2.set_ylabel(r"$\|(B(k_*)+iP_\Omega - w_* I)\psi_N\|_2$")
    ax2.set_title(r"(b) Theorem D: Weyl Singular Sequence ($h=4$)")
    ax2.legend(loc="lower left", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_fock_convergence.pdf")
    plt.close(fig)


def make_fig2(cert6: dict):
    """Fig 2: Analytic h >= 2 separation R_phys = sqrt(h-1) < h/2 = R_Taylor & real-k ell_R(k) curves."""
    hs = np.linspace(2.0, 10.0, 300)  # Strictly restricted to h >= 2!
    r_phys = np.sqrt(hs - 1.0)
    r_tay = 0.5 * hs

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.2))
    ax1.plot(hs, r_tay, "-", color="#c0392b", lw=2.0, label=r"$R_{\mathrm{Taylor}}(\widehat{V},\widehat{H}) = h/2$")
    ax1.plot(hs, r_phys, "-", color="#1b4f72", lw=2.0, label=r"$R_{\mathrm{phys}}(\widehat{V},\widehat{H}) = \sqrt{h-1}$")
    ax1.fill_between(hs, r_phys, r_tay, color="#f5b7b1", alpha=0.35, label=r"Strict gap ($h > 2$)")
    ax1.plot([2.0], [1.0], "ko", ms=5.5, zorder=5)
    ax1.annotate(r"Arcsine tangency ($h=2$)", xy=(2.0, 1.0), xytext=(3.4, 0.9),
                 arrowprops=dict(arrowstyle="->", lw=0.9), fontsize=8.3)
    ax1.set_xlabel(r"Damping ratio $h \geq 2$")
    ax1.set_ylabel(r"Radius $R$")
    ax1.set_xlim(1.8, 10.2)
    ax1.set_title(r"(a) Exact Separation ($h > 2$; tangency at $h=2$)")
    ax1.legend(loc="upper left", frameon=True)

    # Live real-axis localization curves for W5_rat and N8_dyadic from portable exact witnesses
    V5q, H5q, _ = V.load_exact_witness("W5_rat")
    V5 = np.array([[float(x) for x in row] for row in V5q], dtype=np.float64)
    H5 = np.array([[float(x) for x in row] for row in H5q], dtype=np.float64)
    V8q, H8q, _ = V.load_exact_witness("N8_dyadic")
    V8 = np.array([[float(x) for x in row] for row in V8q], dtype=np.float64)
    H8 = np.array([[float(x) for x in row] for row in H8q], dtype=np.float64)

    for label, Vm, Hm, col in [
        ("W5_rat", V5, H5, "#2e86c1"),
        ("N8_dyadic", V8, H8, "#8e44ad"),
    ]:
        k_hi = cert6[label]["k_hi_D"]
        Hs_p = 0.5 * (Hm[1:, 1:] + Hm[1:, 1:].T)
        ev_p, U_p = np.linalg.eigh(Hs_p)
        gam = float(np.min(ev_p))
        D_sq = U_p @ np.diag(np.sqrt(np.maximum(0.0, ev_p / gam - 1.0))) @ U_p.T
        D0, _ = V.feshbach_series(Vm, Hm, 6)
        Hs = D0 * Hm
        ks_grid = np.linspace(0.001, 1.30 * k_hi, 80)
        ells = []
        w = 0.0j
        for ks in ks_grid:
            ev, vr = np.linalg.eig(-(Hs + 1j * ks * Vm))
            idx = int(np.argmin(np.abs(ev - w)))
            w = ev[idx]
            xR = vr[1:, idx] / vr[0, idx]
            ells.append(float(np.linalg.norm(D_sq @ xR)))
        nice = r"Rational $5\times 5$" if label == "W5_rat" else r"Dyadic $8\times 8$"
        ax2.plot(ks_grid, ells, "-", color=col, lw=1.9, label=rf"{nice} ($k^*\mathsf{{D}}={k_hi:.4f}$)")

    ax2.axhline(1.0, color="#c0392b", ls="--", lw=1.3, label=r"Delocalization $\ell_R = 1$ ($\sigma_{\mathrm{ess}}$)")
    ax2.set_xlabel(r"Real scaled wavenumber $k_s = k\mathsf{D}_{\mathrm{hydro}}$")
    ax2.set_ylabel(r"Fock localization $\ell_R(k) = \|\Delta^{1/2} x_R(k)\|_2$")
    ax2.set_title(r"(b) Real-Axis Delocalization on Certified Witnesses")
    ax2.set_ylim(0.0, 1.45)
    ax2.legend(loc="lower right", frameon=True, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_localization_transition.pdf")
    plt.close(fig)


def make_fig3_and_overview(cert6: dict):
    """Fig 3 & assets/overview.png: Live-certified Taylor LB vs Essential-Spectrum UB (zero hardcoded values, clean legend)."""
    keys = ["W5_rat", "N8_dyadic"]
    labels = [r"Rational $5\times 5$ ($W_5$)", r"Dyadic $8\times 8$ ($N_8$)"]
    r_tay = [cert6[k]["R_disc_D_directed_lb"] for k in keys]
    r_loc = [cert6[k]["k_hi_D"] for k in keys]
    d_gam = [cert6[k]["D_hydro_mid"] * cert6[k]["gamma_min_directed_lb"] for k in keys]

    x = np.arange(len(keys))
    w = 0.24

    for out_path, dpi, figsize in [
        (FIG_DIR / "fig3_witness_localization.pdf", None, (7.6, 3.6)),
        (ASSET_DIR / "overview.png", 220, (8.2, 4.0)),
    ]:
        fig, (ax1, ax2) = plt.subplots(1, 2, figsize=figsize, gridspec_kw={"width_ratios": [1.3, 1.0]})

        # Left panel: linear comparison of Taylor LB vs Dilated R_phys UB (strictly outward-rounded labels!)
        b1 = ax1.bar(x - w / 2, r_tay, w, color="#1b4f72", label=r"Exact-$\mathbb{Q}$ poly + Arb $R_{\mathrm{Taylor}}\widehat{\mathsf{D}}$ LB")
        b2 = ax1.bar(x + w / 2, r_loc, w, color="#c0392b", label=r"Arb-50 $R_{\mathrm{phys}}(\widehat{V},\widehat{H})\widehat{\mathsf{D}}$ UB ($k_{\mathrm{real}}^*\mathsf{D}$)")
        ax1.axhline(V.REV_WALL, color="#117864", ls="--", lw=1.5, label=r"Reversible wall $\frac{8}{3\pi} \approx 0.8488$")
        for bar, val in zip(b1, r_tay):
            lo4 = math.floor(val * 1e4) / 1e4
            ax1.text(bar.get_x() + bar.get_width() / 2, val + 0.02, rf"$\geq${lo4:.4f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#1b4f72")
        for bar, val in zip(b2, r_loc):
            hi4 = math.ceil(val * 1e4) / 1e4
            ax1.text(bar.get_x() + bar.get_width() / 2, val + 0.02, rf"$\leq${hi4:.4f}", ha="center", va="bottom", fontsize=8.0, color="#c0392b")
        ax1.set_xticks(x)
        ax1.set_xticklabels(labels)
        ax1.set_ylabel(r"Dimensionless $R \cdot \widehat{\mathsf{D}}_{\mathrm{hydro}}$")
        ax1.set_ylim(0.0, 1.05)
        ax1.set_title(r"(a) Certified Germ vs. Fock First-Sheet Radius")
        ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=True, fontsize=8.0)

        # Right panel: log-scale view of small scales (D_hat = gamma_min*D vs k_real*D vs R_Taylor*D)
        b3 = ax2.bar(x - w, d_gam, w, color="#d4ac0d", label=r"Dilated diffusivity $\widehat{\mathsf{D}} = \gamma_{\min}\mathsf{D}$")
        b4 = ax2.bar(x, r_loc, w, color="#c0392b", label=r"Contact $k_{\mathrm{real}}^*\mathsf{D} \approx \sqrt{\widehat{\mathsf{D}}}$")
        b5 = ax2.bar(x + w, r_tay, w, color="#1b4f72", label=r"Germ LB $R_{\mathrm{disc}}\mathsf{D}$")
        ax2.set_yscale("log")
        ax2.set_ylim(1e-3, 3.0)
        ax2.set_xticks(x)
        ax2.set_xticklabels([r"$W_5$", r"$N_8$"])
        ax2.set_ylabel(r"Scale (log)")
        ax2.set_title(r"(b) Coercivity Hierarchy (Log Scale)")
        ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=True, fontsize=8.0)

        fig.tight_layout()
        if dpi:
            fig.savefig(out_path, dpi=dpi)
            plt.close(fig)
            # Strip non-essential PNG text chunks for deterministic output
            im = Image.open(out_path)
            im2 = Image.new(im.mode, im.size)
            data_pixels = im.get_flattened_data() if hasattr(im, "get_flattened_data") else list(im.getdata())
            im2.putdata(list(data_pixels))
            im2.save(out_path, format="PNG")
        else:
            fig.savefig(out_path)
            plt.close(fig)


def main():
    cert6 = V.check_6_arb50_witness_certificates()
    make_fig1()
    make_fig2(cert6)
    make_fig3_and_overview(cert6)
    print("Generated all 3 PDF figures + clean assets/overview.png live from verify.py!")


if __name__ == "__main__":
    main()
