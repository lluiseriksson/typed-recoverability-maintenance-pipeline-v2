"""Zero-float pytest suite for ARR-2026-34XCH3HCWK9ENB44 (v2)."""

from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    errors = ast_zero_float_audit.run_audit(ROOT)
    assert errors == [], f"Zero-float audit violations: {errors}"


def test_suite_1_static_reattachment() -> None:
    res = exact_verify.verify_suite_1_static_reattachment()
    assert res["status"] == "PASS"
    assert res["counterexample_F_cl_pow4"] == "157608/157609"


def test_suite_2_petz_markov_cmi() -> None:
    res = exact_verify.verify_suite_2_petz_markov_cmi()
    assert res["status"] == "PASS"
    assert res["exact_petz_recovery_residual"] == "0"


def test_suite_3_davies_omega0_dirichlet() -> None:
    res = exact_verify.verify_suite_3_davies_omega0_dirichlet()
    assert res["status"] == "PASS"
    assert res["s_weighted_dirichlet_verified_s"] == ["0", "1/2", "1"]


def test_suite_4_nonlinear_rate_sandwich() -> None:
    res = exact_verify.verify_suite_4_nonlinear_rate_sandwich()
    assert res["status"] == "PASS"
    assert res["sharp_qubit_mlsi_holds"] is True
    assert res["general_D_sandwich_holds"] is True


def test_suite_5_tight_binding_chain() -> None:
    res = exact_verify.verify_suite_5_tight_binding_chain()
    assert res["status"] == "PASS"
    assert res["sylvester_gap_certified"] is True


def test_suite_6_bato_swap_and_sign() -> None:
    res = exact_verify.verify_suite_6_bato_swap_and_sign()
    assert res["status"] == "PASS"
    assert res["pinching_pythagoras_residual"] == "0"


def test_suite_7_six_obstructions() -> None:
    res = exact_verify.verify_suite_7_six_obstructions()
    assert res["status"] == "PASS"
    assert res["obstruction_2A_product_state_rate_over_gamma"] == "98/625"


def test_suite_8_end_to_end_pipeline() -> None:
    res = exact_verify.verify_suite_8_end_to_end_pipeline()
    assert res["status"] == "PASS"
    assert len(res["rows"]) == 7
