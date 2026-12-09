"""AST Zero-Float Audit for src/ and tests/.

Enforces strictly zero floating-point literals, float() casts, complex floats,
or floating-point scientific libraries (numpy/scipy/math) across all
verification code in src/ and tests/.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden import from '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}(...)'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                errors.append(f"{path}:{node.lineno}: forbidden float evaluation '.{node.func.attr}()'")
    return errors


def run_audit(repo_root: Path | None = None) -> list[str]:
    root = repo_root or Path(__file__).resolve().parent.parent
    errors: list[str] = []
    for sub in ("src", "tests"):
        target = root / sub
        if not target.exists():
            continue
        for pyfile in sorted(target.rglob("*.py")):
            errors.extend(audit_file(pyfile))
    return errors


def main() -> int:
    errors = run_audit()
    if errors:
        for err in errors:
            print(f"ZERO-FLOAT VIOLATION: {err}", file=sys.stderr)
        return 1
    print("AST ZERO-FLOAT AUDIT PASSED: 0 float literals, 0 float casts, 0 float libraries across src/ and tests/.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
