# From Static Recoverability to Maintenance Power: A Finite-Dimensional Typed-Contract Pipeline with Exact Davies ω = 0 Obstructions and Two-Sided Power Envelopes

**Canonical AIRR.SCIENCE Record:** [ARR-2026-34XCH3HCWK9ENB44 (v2)](https://airr.science/papers/ARR-2026-34XCH3HCWK9ENB44/)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Licenses:** Code & Data: MIT (`LICENSE`) · Manuscript: CC-BY-4.0 (`LICENSES/MANUSCRIPT.md`) · Metadata: CC0-1.0

## Overview

Version 2 is a complete, self-contained, formally verified finite-dimensional reconstruction of `ARR-2026-34XCH3HCWK9ENB44` resolving every mathematical, logical, and reproducibility defect of Version 1:

1. **Stage 1 — Static Recoverability & Conditional-Reattachment Repair (`lean/StaticRecovery.lean`, Suites 1–2):**
   - Explicitly refutes v1's Theorem 3.2 ($A_0=B_0=10I, X_0=I, A=5I, X=\tfrac{1}{2}I, B=10I \implies \Delta^{(12)}=0$ yet $\Delta^{(22)}=\tfrac{1}{20}I$ and exact $F_{\mathrm{cl}}(\Gamma,\tilde{\Gamma})^4 = 157608/157609 < 1$).
   - Proves exact Schur-complement preservation, Frobenius decomposition $\|\Gamma-\tilde{\Gamma}\|_{\mathrm{HS}}^2 = 2\|\Delta^{(12)}\|_{\mathrm{HS}}^2 + \|\Delta^{(22)}\|_{\mathrm{HS}}^2$, repaired two-block bound $1 - F_{\mathrm{cl}} \le \tfrac{1}{12 m^2}(2\|\Delta^{(12)}\|_{\mathrm{HS}}^2 + \|\Delta^{(22)}\|_{\mathrm{HS}}^2)$, and finite-dimensional CMI/Petz recovery closure.
2. **Stage 2 — Davies $\omega = 0$ Sector Decoupling & Non-Linearized Rate Inheritance (`lean/DaviesOmegaZero.lean`, Suites 3–5):**
   - Proves the exact $s$-weighted Dirichlet identity $\mathcal{E}_{\sigma,s}^{(0)}(O) = \tfrac{1}{2}\sum_\alpha \gamma_\alpha(0)\|[S_\alpha(0), O]\|_{2,\sigma,s}^2$ for all $s \in [0, 1]$ (GNS and KMS).
   - Proves the non-linearized arbitrary-dimension two-sided coherence-rate sandwich $2(\mu_{\min}/\mu_{\max})\lambda_{\mathcal{S}}^{(0)} \le r_\Delta^{(0)}(\rho) \le 2(\mu_{\max}/\mu_{\min})\Lambda_{\mathcal{S}}^{(0)}$ and exact qubit $\operatorname{artanh}$ MLSI bounds $2\Gamma \le r_\Delta^{(0)}(\rho) \le 2\frac{\operatorname{artanh}(R)}{R}\Gamma$.
3. **Stage 3 & Six Sharp Obstructions (`lean/MaintenanceAndPipeline.lean`, Suites 6–8):**
   - Proves the exact one-step BATO work identity $W = (F_\beta^S(\rho') - F_\beta^S(\rho_{\delta t})) + k_B T(I_{\mathrm{out}} - I_{\mathrm{in}}) + k_B T \Sigma_{\mathrm{bath}}$, $\epsilon$-efficient paired lower bounds, and exact fresh-copy SWAP achievability $P_{\mathrm{extra}}^\star(\rho) = k_B T \dot{C}_{\Delta,\mathrm{loss}}(\rho)$, closing the two-sided power sandwich $k_B T r_\Delta^\downarrow(r) C_\Delta(\rho) \le P_{\mathrm{extra}}^\star(\rho) \le k_B T r_\Delta^\uparrow(r) C_\Delta(\rho)$.
   - Proves six sharp obstructions breaking every pipeline arrow (marginal mismatch, product-state $\omega=0$ floor $\Gamma_{01}^{(0)} = \tfrac{98}{625}\gamma(0)$, 4-level DFS loophole, $\mathbb{Z}_2$-odd dark coupling, incoherent-battery restoration no-go, wasteful paired baseline / correlation borrowing / lower-vs.-upper inversion, and non-covariant negative $\dot{C}_{E,\mathrm{loss}}$).
   - Instantiates all three contracts on the analytically solvable gapped tight-binding chain $H_{\mathrm{tb}}(q) = B(q)^T B(q)$ ($\Delta_{\mathrm{gap}}(q) \ge (1-q)^2/q$), proving exact exponential collar-width power suppression $P_{\mathrm{extra}}^\star(\rho) = \Theta(q^{4r}) C_\Delta(\rho)$ with $2\times$ exponent amplification over static leakage $p_C(r) = \Theta(q^{2r})$, paired with reproducible open-boundary TFIM witness diagnostics ($N \in \{4, 6, 8, 10\}$).

## Reproducibility

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build & 45-theorem axiom audit
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. AST zero-float audit & exact SymPy/Fraction verification suite
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v

# 3. Regenerate vector PDF figures & TFIM diagnostic benchmark
python scripts/generate_figures.py
```
