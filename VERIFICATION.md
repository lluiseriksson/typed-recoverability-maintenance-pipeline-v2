# Verification Report — ARR-2026-34XCH3HCWK9ENB44 (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- Toolchain: `leanprover/lean4:v4.36.0`
- Compiler flags: `-DwarningAsError=true`
- Modules: `FieldCore.lean`, `StaticRecovery.lean`, `DaviesOmegaZero.lean`, `MaintenanceAndPipeline.lean`, `AuditAxioms.lean`
- Audited headline theorems: **45 / 45** (`TypedPipeline.*`)
- `sorry` count: **0** | `native_decide` count: **0** | compiler warnings: **0**
- Axiom audit (`lake env lean -DwarningAsError=true lean/AuditAxioms.lean`): every theorem depends strictly on standard Lean axioms within `[propext, Classical.choice, Quot.sound]`.

## 2. AST Zero-Float Exact Rational/SymPy Suite
- Audit command: `python src/ast_zero_float_audit.py` -> **PASSED** (0 float literals, 0 float/complex casts, 0 `numpy`/`scipy`/`math`/`mpmath` imports, 0 `.evalf()` calls across `src/` and `tests/`).
- Verification command: `python src/exact_verify.py` -> **8/8 suites PASSED** (output certified in `data/exact_pipeline_certificates.json`).
- Pytest command: `pytest -W error -v` -> **9/9 PASSED**.

## 3. Manuscript & Presentation Gate
- LaTeX build: `pdflatex` + `bibtex` (zero warnings, zero overfull hboxes, 21 pages A4).
- Page-1 AIRR.SCIENCE vertical archive stamp + affiliation check (`check_pdf_presentation.py`): **PASSED** (0 errors).
- Legacy archive string check: **0 matches** across repository and `paper.pdf`.
