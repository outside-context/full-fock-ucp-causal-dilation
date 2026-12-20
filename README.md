# A Universal Completely Positive Realization of Rank-One Selected Roots and Its Fock-Space Localization Threshold

This work constructs a universal damping-only unital completely positive (UCP) full-Fock dilation lifting arbitrary causal dissipative operator pencils onto unit-damping normal realizations, proves a sharp impossibility obstruction at rank two, and characterizes the construction's Fock localization--delocalization threshold into the essential spectrum.

![Overview](assets/overview.png)

Companion artifact bundle for **[paper/main.pdf](paper/main.pdf)** (15 pp., 3 figures, 1 table) and **[THEOREM_MAP.json](THEOREM_MAP.json)**.

## Main Results

- **Theorem A (Universal Rank-One Full-Fock UCP Realization):** A damping-only Stinespring isometry on Voiculescu's full Fock space lifts all bounded controls simultaneously onto a unit-damping normal realization (unitarily equivalent for invertible `L` to Anshelevich's two-leg free-Meixner Fock template, `arXiv:math/0702158`), preserving reality, reversibility, and depth-`d` moments/hydrodynamic Taylor jets through order `2d+1`.
- **Theorem B (Sharp Rank-Two Linear-Lift Obstruction):** For `S = diag(1, 1, -delta)` (`delta > 0`), no real-linear Hermiticity-preserving map on `Herm(3)` simultaneously realizes both lower-half-plane selected roots via a fixed rank-2 projection; the obstruction vanishes sharply at `delta = 0`.
- **Theorem C (Tube Stability & Picard Convergence):** Rank-one tube factorization excludes invisible collisions in the forward tube; depth-`d` truncation equals the `d`-th Picard iterate of a strict holomorphic self-map of the lower half-plane, yielding geometric convergence and a tube-radius supremum reduction.
- **Theorem D (Fock Localization--Delocalization Transition):** For this Fock dilation at a chosen reference scale `gamma_0 <= gamma_min`, an exact block-LDU factorization gives a first-contact threshold between discrete simplicity (`max(ell_R, ell_L) < 1`) and essential-spectrum delocalization (`ell_R = 1` or `ell_L = 1`, specializing on real `k` to `Im omega_h = -1`), paired with a Borel--Caratheodory bound on finite-depth truncations.

## Installation & Verification

Install Python dependencies (`Python >= 3.10`):
```bash
pip install -r requirements.txt
```

- **Exact-Q / 50-digit Arb certificates & regression suite (7/7 checks, ~5s):**
  ```bash
  python3 -B -O scripts/verify.py
  ```
  Check 6 executes Proposition 6.2 on `W5` and `N8` over exact `Q` (`flint.fmpq_mat`) and 50-digit Arb (dimensions, symmetry, conservation, `Z_2`-parity, contraction, unscaled `D_hydro`/`gamma_min` enclosures, exact discriminants, strict coercivity separation, cyclic angular chord-bounded & endpoint-verified Neumann--Rouche isolation). Checks 1--5 & 7 are numerical regression tests (Choi CP threshold `>= -1e-12`, observed `-1.35e-16`; `W5` Taylor jet threshold `< 1e-8`, observed `1.24e-10` at `d=3`; Theorem B perturbative comparison; Picard, Weyl, and `h=2` arcsine checks).
- **End-to-end negative controls (33/33 `VerificationError` mutations):**
  ```bash
  python3 -B -O scripts/test_verify_negative.py
  ```
- **Regenerate figures (`paper/figures/*.pdf` and `assets/overview.png`):**
  ```bash
  python3 -B -O scripts/make_figures.py
  ```
- **Zero-Mathlib Lean 4 (`v4.36.0`) supporting algebra (`1,288` LOC, `62` public theorems, `26` headline / `173` audited declarations):**
  ```bash
  cd lean && lake build
  ```

## Trust Boundaries & AI Provenance

| Component | Scope & Verification Standard |
|---|---|
| `paper/main.pdf` | Conventional analytic proofs of Theorems A--D (full-Fock completion, Denjoy--Wolff, Picard/Rouche/Galerkin, block-LDU, Weyl sequences, Borel--Caratheodory). |
| `scripts/verify.py` | Self-contained exact-Q discriminants + 50-digit Arb Neumann--Rouche branch isolation on `W5` and `N8`; full Choi-matrix CP, Picard iterates, Weyl residuals, and `h > 2` checks. |
| `lean/` | Supporting rational/algebraic identities only (`supporting_algebra`, standard axioms); does not formalize functional calculus, Fock Stinespring, CP, or analytic convergence. |

**AI Assistance Disclosure:** This work was produced through AI-assisted mathematical research under human direction, with automated multi-model adversarial review and machine verification. All supporting algebraic identities (Lean 4) and computational certificates (`scripts/verify.py`) were independently machine-checked; a complete line-by-line human proof audit has not yet been performed, and the authors take responsibility for addressing any reported errors.
