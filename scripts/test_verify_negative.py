#!/usr/bin/env python3
"""
End-to-end fail-closed negative-control test suite for scripts/verify.py (v6).
Every test injects an invalid-input or adversarial mathematical/coverage/scale mutation
into verify.check_* or its core builders and requires verify.VerificationError
(33 end-to-end negative controls, including exact-rational contraction scaling by 1 + 1e-13,
1e-6 witness perturbations, symmetry/conservation/Z2-parity breaks, segment half-width gap
0.4901, 2*H damping rescaling, angular chord mismatch, and nonpositive subdivision count).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import copy
from fractions import Fraction
import json
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as V


def expect_fail(name: str, fn):
    try:
        fn()
    except V.VerificationError as exc:
        return {"test": name, "caught": True, "error": str(exc)[:140]}
    raise RuntimeError(f"NEGATIVE CONTROL FAILED TO CATCH MUTATION: {name}")


def main() -> int:
    raw = json.loads(V.DATA_PATH.read_text())
    theta8 = list(raw["N8_dyadic"]["provenance_theta"])
    V5q, H5q, nE5 = V.load_exact_witness("W5_rat")
    V8q, H8q, nE8 = V.load_exact_witness("N8_dyadic")
    V5_fp = np.array([[float(x) for x in row] for row in V5q], dtype=np.float64)
    H5_fp = np.array([[float(x) for x in row] for row in H5q], dtype=np.float64)

    cases = []

    # 1-5: End-to-end mutations of check_1_stinespring_ucp_and_choi
    cases.append(("01_check1_non_coercive_H_perp", lambda: V.check_1_stinespring_ucp_and_choi(H_perp_override=np.diag([0.8, 2.0]))))
    cases.append(("02_check1_negative_H_perp_eig", lambda: V.check_1_stinespring_ucp_and_choi(H_perp_override=np.diag([-0.5, 2.0]))))
    cases.append(("03_check1_nonzero_A_vacuum_coupling", lambda: V.check_1_stinespring_ucp_and_choi(
        T_override=np.array([[0.0, 0.25, 0.0], [0.25, 0.5, 0.0], [0.0, 0.0, -0.5]], dtype=np.complex128))))
    cases.append(("04_check1_nonhermitian_A_breaks_normality", lambda: V.check_1_stinespring_ucp_and_choi(
        T_override=np.array([[0.0, 0.0, 0.0], [0.0, 1.0, 0.8], [0.0, 0.0, 2.0]], dtype=np.complex128))))
    cases.append(("05_builder_shape_mismatch", lambda: V.build_fock_ucp_truncated(np.eye(2), np.eye(4), 2)))

    # 6-8: Core builder & selected-root domain preconditions
    cases.append(("06_selected_root_lower_halfplane_w", lambda: V.selected_root_tube(np.diag([1.0, -1.0]), np.eye(2), 1.0 - 2.0j)))
    cases.append(("07_selected_root_rank2_not_unique", lambda: V.selected_root_tube(np.diag([1.0, 1.0, -1.0]), np.diag([0.0, 1.0, 0.0]), 1.0 + 2.0j)))
    cases.append(("08_real_normal_non_coercive_H", lambda: V.build_fock_real_normal(V5_fp, -H5_fp, 1)))

    # 9-11: End-to-end mutations of check_3_rank2_obstruction (Theorem B)
    cases.append(("09_check3_delta_zero_endpoint", lambda: V.check_3_rank2_obstruction(delta=0.0)))
    cases.append(("10_check3_delta_negative", lambda: V.check_3_rank2_obstruction(delta=-0.5)))
    cases.append(("11_feshbach_zero_diffusion", lambda: V.feshbach_series(np.zeros((3, 3)), np.diag([0.0, 1.0, 2.0]))))

    # 12-13: End-to-end mutations of check_4_picard_and_tube_stability (Theorem C)
    cases.append(("12_check4_wrong_weinstein_sign", lambda: V.check_4_picard_and_tube_stability(det_sign=+1.0)))
    cases.append(("13_check4_zero_weinstein_sign", lambda: V.check_4_picard_and_tube_stability(det_sign=0.0)))

    # 14-16: End-to-end mutations of check_5_theorem_d_analytic_weyl_ldu (Theorem D)
    cases.append(("14_check5_h_eq_2_no_strict_separation", lambda: V.check_5_theorem_d_analytic_weyl_ldu(h_list=(2, 4))))
    cases.append(("15_check5_h_lt_2_invalid_branch", lambda: V.check_5_theorem_d_analytic_weyl_ldu(h_list=(1.5, 4))))
    cases.append(("16_check5_weyl_off_resonance_shift", lambda: V.check_5_theorem_d_analytic_weyl_ldu(weyl_w_shift=0.5)))

    # 17-24: End-to-end mutations of check_6_arb50_witness_certificates (exact rational targets & zero-tolerance contraction!)
    def mut_17_theta8_tiny_1e6_shift():
        th_bad = list(theta8)
        th_bad[0] += 1e-6  # Tiny 1e-6 parameter perturbation must violate exact 8-decimal Table 1 bounds!
        V.check_6_arb50_witness_certificates(n8_theta_override=th_bad)
    cases.append(("17_check6_theta8_0_tiny_1e6_perturb", mut_17_theta8_tiny_1e6_shift))

    def mut_18_theta8_idx3_perturb():
        th_bad = list(theta8)
        th_bad[3] += 3e-2
        V.check_6_arb50_witness_certificates(n8_theta_override=th_bad)
    cases.append(("18_check6_theta8_3_perturb", mut_18_theta8_idx3_perturb))

    def mut_19_inflated_R_disc_table_target():
        t_bad = copy.deepcopy(V.PUBLISHED_TABLE_TARGETS)
        t_bad["N8_dyadic"]["R_disc_D_lb"] = Fraction(902999, 10**5)
        V.check_6_arb50_witness_certificates(targets_override=t_bad)
    cases.append(("19_check6_inflated_N8_R_target", mut_19_inflated_R_disc_table_target))

    def mut_20_inflated_W5_R_target():
        t_bad = copy.deepcopy(V.PUBLISHED_TABLE_TARGETS)
        t_bad["W5_rat"]["R_disc_D_lb"] = Fraction(95, 100)
        V.check_6_arb50_witness_certificates(targets_override=t_bad)
    cases.append(("20_check6_inflated_W5_R_target", mut_20_inflated_W5_R_target))

    def mut_21_shifted_W5_crossing_target():
        t_bad = copy.deepcopy(V.PUBLISHED_TABLE_TARGETS)
        t_bad["W5_rat"]["k_hi_D"] = Fraction(65, 1000)
        V.check_6_arb50_witness_certificates(targets_override=t_bad)
    cases.append(("21_check6_tightened_W5_crossing_target", mut_21_shifted_W5_crossing_target))

    def mut_22_superluminal_W5_1_plus_1e13():
        # Exact rational scaling by (1 + 10^-13) must fail exact rational contraction (zero tolerance)!
        scale = Fraction(10**13 + 1, 10**13)
        V5_bad = [[x * scale for x in row] for row in V5q]
        V.check_6_arb50_witness_certificates(w5_V_override=V5_bad)
    cases.append(("22_check6_superluminal_W5_1p1e13_exact_Q", mut_22_superluminal_W5_1_plus_1e13))

    def mut_23_superluminal_N8_exact_Q():
        scale = Fraction(1001, 1000)
        V8_bad = [[x * scale for x in row] for row in V8q]
        V._arb50_full_witness_certificate("N8_bad", V8_bad, H8q, nE8, r_iso=0.03, targets=V.PUBLISHED_TABLE_TARGETS["N8_dyadic"], n_seg=16)
    cases.append(("23_check6_superluminal_N8_exact_Q", mut_23_superluminal_N8_exact_Q))

    def mut_24_non_coercive_H5_in_arb_cert():
        H5_bad = [[-x for x in row] for row in H5q]
        V._arb50_full_witness_certificate("W5_noncoer", V5q, H5_bad, nE5, r_iso=0.03, targets=V.PUBLISHED_TABLE_TARGETS["W5_rat"], n_seg=16)
    cases.append(("24_check6_non_coercive_W5", mut_24_non_coercive_H5_in_arb_cert))

    def mut_25_parity_break_W5_V44():
        V5_bad = [list(row) for row in V5q]
        V5_bad[4][4] = Fraction(1, 16384)
        V.check_6_arb50_witness_certificates(w5_V_override=V5_bad)
    cases.append(("25_check6_parity_break_W5_V44", mut_25_parity_break_W5_V44))

    def mut_26_conservation_break_W5_H00():
        H5_bad = [list(row) for row in H5q]
        H5_bad[0][0] = Fraction(1, 10**12)
        V._arb50_full_witness_certificate("W5_H00", V5q, H5_bad, nE5, r_iso=0.03, targets=V.PUBLISHED_TABLE_TARGETS["W5_rat"], n_seg=16)
    cases.append(("26_check6_conservation_break_W5_H00", mut_26_conservation_break_W5_H00))

    def mut_27_symmetry_break_W5_V20():
        V5_bad = [list(row) for row in V5q]
        V5_bad[2][0] = Fraction(10**15 - 1, 10**15)
        V.check_6_arb50_witness_certificates(w5_V_override=V5_bad)
    cases.append(("27_check6_symmetry_break_W5_V20", mut_27_symmetry_break_W5_V20))

    # 28-29: End-to-end mutations of check_7_arcsine_and_real_normal_structure
    cases.append(("28_check7_arcsine_wrong_h3", lambda: V.check_7_arcsine_and_real_normal_structure(h_arcsine=3.0)))
    cases.append(("29_check7_arcsine_non_coercive_h0p5", lambda: V.check_7_arcsine_and_real_normal_structure(h_arcsine=0.5)))

    # 30-33: Segment coverage, scale-pinning, angular chord-bound, and nonpositive subdivision controls
    def mut_30_segment_halfwidth_gap_0p4901():
        V._arb50_full_witness_certificate(
            "W5_gap", V5q, H5q, nE5, r_iso=0.03,
            targets=V.PUBLISHED_TABLE_TARGETS["W5_rat"], n_seg=24, seg_half_factor="0.4901"
        )
    cases.append(("30_check6_segment_halfwidth_gap_0p4901", mut_30_segment_halfwidth_gap_0p4901))

    def mut_31_W5_double_H_scale_pin():
        H5_doubled = [[2 * x for x in row] for row in H5q]
        V.check_6_arb50_witness_certificates(w5_H_override=H5_doubled)
    cases.append(("31_check6_W5_double_H_scale_pin", mut_31_W5_double_H_scale_pin))

    def mut_32_angular_chord_mismatch():
        V._arb50_full_witness_certificate(
            "W5_chord", V5q, H5q, nE5, r_iso=0.03,
            targets=V.PUBLISHED_TABLE_TARGETS["W5_rat"], n_seg=24, chord_scale="0.99"
        )
    cases.append(("32_check6_angular_chord_mismatch", mut_32_angular_chord_mismatch))

    def mut_33_nonpositive_n_seg():
        V._arb50_full_witness_certificate(
            "W5_nseg0", V5q, H5q, nE5, r_iso=0.03,
            targets=V.PUBLISHED_TABLE_TARGETS["W5_rat"], n_seg=0
        )
    cases.append(("33_check6_nonpositive_n_seg", mut_33_nonpositive_n_seg))

    results = [expect_fail(name, fn) for name, fn in cases]
    print(json.dumps({"status": "ALL_END_TO_END_NEGATIVE_CONTROLS_PASS", "count": len(results), "tests": results}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
