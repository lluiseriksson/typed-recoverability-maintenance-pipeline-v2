"""Generate publication-quality vector PDF figures and reproducible TFIM benchmark data
for ARR-2026-34XCH3HCWK9ENB44 (v2).

Note: Plotting and floating-point exact diagonalization for the TFIM diagnostic
benchmark live strictly in scripts/ (outside src/ and tests/, which remain 100%
zero-float and AST-audited).
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
DATA_DIR = ROOT / "data"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
})


def make_fig1_pipeline_and_counterexample() -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(11.2, 4.1), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # Panel (a): Typed-contract pipeline diagram with obstruction arrows
    ax0.set_xlim(0, 10)
    ax0.set_ylim(0, 6.2)
    ax0.axis("off")
    ax0.set_title("(a) Typed-Contract Pipeline and Arrow-Breaking Obstructions", fontweight="bold", pad=8)

    boxes = [
        (0.3, 3.6, 2.7, 1.85, "#E8F1FA", "#1F5A99",
         "Stage 1: Static (C1)\nCMI / Petz / Schur\n$I(A:C|B) \\leq \\varepsilon_{\\mathrm{stat}}(r)$\n$\\Delta^{(12)}, \\Delta^{(22)}$ control"),
        (3.65, 3.6, 2.7, 1.85, "#EAF7EE", "#1E7A44",
         "Stage 2: Davies (C2)\n$\\omega=0$ Rate Inheritance\n$\\Delta\\circ\\mathcal{T}_t=\\mathcal{T}_t\\circ\\Delta$\n$r_\\Delta^\\downarrow(r) \\leq r_\\Delta \\leq r_\\Delta^\\uparrow(r)$"),
        (7.0, 3.6, 2.7, 1.85, "#FDF3E7", "#B85D19",
         "Stage 3: BATO (C3)\nTwo-Sided Envelopes\nSWAP achievability\n$k_BT r_\\Delta^\\downarrow C_\\Delta \\leq P_{\\mathrm{extra}}^\\star \\leq k_BT r_\\Delta^\\uparrow C_\\Delta$"),
    ]
    for x, y, w, h, fc, ec, text in boxes:
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.12,rounding_size=0.18",
                           facecolor=fc, edgecolor=ec, linewidth=1.4)
        ax0.add_patch(p)
        ax0.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=8.0, color="#1a1a1a")

    # Arrows between stages
    ax0.annotate("", xy=(3.55, 4.52), xytext=(3.1, 4.52),
                 arrowprops=dict(arrowstyle="->", lw=1.8, color="#222222"))
    ax0.annotate("", xy=(6.9, 4.52), xytext=(6.45, 4.52),
                 arrowprops=dict(arrowstyle="->", lw=1.8, color="#222222"))

    # Obstruction boxes underneath
    obs_boxes = [
        (0.25, 0.45, 2.8, 2.1, "#FDECEC", "#A62626",
         "Obstruction 1 (Stage 1)\nv1 Thm 3.2 refuted:\n$\\Delta^{(12)}=0$ yet $\\Delta^{(22)}=\\frac{1}{20}I$\n$F_{\\mathrm{cl}}^4 = 157608/157609 < 1$"),
        (3.55, 0.45, 2.9, 2.1, "#FDECEC", "#A62626",
         "Obstructions 2 & 5 (1 $\\not\\to$ 2)\n• Product state, $\\Gamma^{(0)}=\\frac{98}{625}\\gamma$\n• 4-lvl DFS ($r_\\Delta=0$)\n• $\\gamma(0)=0$ or $\\mathbb{Z}_2$-odd $S$\n• Non-covariant $\\dot{C}_{E,\\mathrm{loss}}<0$"),
        (6.95, 0.45, 2.8, 2.1, "#FDECEC", "#A62626",
         "Obstructions 3 & 4 (2 $\\not\\to$ 3)\n• Incoherent battery No-Go\n• Wasteful baseline (v1 Thm 5.4)\n• $S$–$W$ correlation borrowing\n• Lower $\\neq$ upper (v1 Cor 6.3)"),
    ]
    for x, y, w, h, fc, ec, text in obs_boxes:
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.10,rounding_size=0.15",
                           facecolor=fc, edgecolor=ec, linewidth=1.1, linestyle="--")
        ax0.add_patch(p)
        ax0.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=7.4, color="#5c1010")

    for cx in (1.65, 5.0, 8.35):
        ax0.annotate("", xy=(cx, 2.68), xytext=(cx, 3.48),
                     arrowprops=dict(arrowstyle="<-", lw=1.2, color="#A62626", ls="--"))

    # Panel (b): Exact Stage 1 refutation curve along Delta^(12) = 0 manifold
    m_vals = np.linspace(0.15, 0.999, 300)
    # A0 = B0 = 10, X0 = 1; local channel A = 10*m, X = m, B = 10 => Delta^(12) = 0 identically!
    # B_tilde = 10 + (1/100)*(10*m - 10) = 10 - (1 - m)/10
    # Delta^(22) = (1 - m)/10
    A_v = 10.0 * m_vals
    X_v = m_vals
    B_v = np.full_like(m_vals, 10.0)
    Bt_v = 10.0 - (1.0 - m_vals) / 10.0
    detG = A_v * B_v - X_v ** 2
    detGt = A_v * Bt_v - X_v ** 2
    detM = A_v * (0.5 * (B_v + Bt_v)) - X_v ** 2
    F_cl = (detG * detGt / (detM ** 2)) ** 0.25
    infid = 1.0 - F_cl

    # Repaired bound: (1 / (12 * m_eig^2)) * (Delta^(22))^2, where m_eig = min eig of G, Gt
    m_eig = 0.5 * ((A_v + Bt_v) - np.sqrt((A_v - Bt_v) ** 2 + 4.0 * X_v ** 2))
    delta22 = (1.0 - m_vals) / 10.0
    repaired_ub = (delta22 ** 2) / (12.0 * m_eig ** 2)

    ax1.semilogy(m_vals, infid, color="#1F5A99", lw=2.0, label=r"Exact $1 - F_{\mathrm{cl}}(\Gamma,\tilde{\Gamma})$ ($\Delta^{(12)}\equiv 0$)")
    ax1.semilogy(m_vals, repaired_ub, color="#1E7A44", lw=1.8, ls="--",
                 label=r"Repaired Thm 3.1: $\frac{1}{12 m^2}\|\Delta^{(22)}\|_{\mathrm{HS}}^2$")
    # Highlight exact counterexample m = 0.5
    f_ce = 1.0 - (157608.0 / 157609.0) ** 0.25
    ax1.scatter([0.5], [f_ce], color="#C62828", s=45, zorder=5,
                label=r"Exact $m=\frac{1}{2}$: $F_{\mathrm{cl}}^4=\frac{157608}{157609}$")
    ax1.axvline(0.5, color="#C62828", ls=":", lw=1.0, alpha=0.7)
    ax1.set_xlabel(r"Local channel contraction $m_{\mathrm{ch}}$ ($A = m_{\mathrm{ch}} A_0,\; \Delta^{(12)} \equiv 0$)")
    ax1.set_ylabel(r"Infidelity $1 - F_{\mathrm{cl}}(\Gamma,\tilde{\Gamma})$")
    ax1.set_title("(b) Refutation of v1 Thm 3.2 & Repaired Bound", fontweight="bold", pad=8)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax1.set_ylim(1e-12, 1e-2)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_typed_pipeline_architecture.pdf")
    plt.close(fig)


def make_fig2_collar_power_suppression() -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(11.2, 4.1))

    r_vals = np.arange(0, 11)
    colors = {1/3: "#1F5A99", 1/2: "#1E7A44", 2/3: "#B85D19"}
    labels_q = {1/3: "1/3", 1/2: "1/2", 2/3: "2/3"}

    # Panel (a): Static p_C(r) vs dynamical Gamma_01^(0)(r)/gamma(0)
    for q in (1/3, 1/2, 2/3):
        N = r_vals + 2
        pC = ((1.0 - q**2) / (1.0 - q**(2 * N))) * (q**(2 * (r_vals + 1)))
        Gamma_norm = 0.5 * (pC ** 2)
        c = colors[q]
        lq = labels_q[q]
        ax0.semilogy(r_vals, pC, marker="o", ms=4.2, lw=1.5, ls="--", color=c,
                     label=rf"Static $p_C(r)$, $q={lq}$ ($\propto q^{{2r}}$)")
        ax0.semilogy(r_vals, Gamma_norm, marker="s", ms=4.2, lw=1.9, ls="-", color=c,
                     label=rf"Dynamical $\Gamma_{{01}}^{{(0)}}/\gamma(0)$, $q={lq}$ ($\propto q^{{4r}}$)")

    ax0.set_xlabel(r"Collar width $r = N - 2$")
    ax0.set_ylabel("Dimensionless leakage / rate")
    ax0.set_title(r"(a) Exact $2\times$ Exponent Amplification on $H_{\mathrm{tb}}(q)$", fontweight="bold", pad=8)
    ax0.grid(True, which="both", alpha=0.25)
    ax0.legend(loc="lower left", fontsize=7.4, ncol=1, frameon=True, framealpha=0.92)
    ax0.set_ylim(1e-22, 2.0)

    # Panel (b): Two-sided power envelope sandwich for q = 1/2, mu_min = 1/4, mu_max = 3/4, r0=3/10, R=1/2
    r_b = np.arange(0, 9)
    q = 0.5
    N_b = r_b + 2
    pC_b = ((1.0 - q**2) / (1.0 - q**(2 * N_b))) * (q**(2 * (r_b + 1)))
    Gamma_b = 0.5 * (pC_b ** 2)

    mu_min, mu_max = 0.25, 0.75
    r0, R = 0.3, 0.5
    p_d, q_d = 0.65, 0.35
    C_Delta = -p_d * np.log(p_d) - q_d * np.log(q_d) + mu_max * np.log(mu_max) + mu_min * np.log(mu_min)
    artanh_R = np.arctanh(R)
    exact_factor = ((R**2 - r0**2) / R) * artanh_R / C_Delta  # exact r_Delta / Gamma_01

    gen_lo = 2.0 * (mu_min / mu_max) * Gamma_b
    qubit_lo = 2.0 * Gamma_b
    exact_swap = exact_factor * Gamma_b
    qubit_hi = 2.0 * (artanh_R / R) * Gamma_b
    gen_hi = 2.0 * (mu_max / mu_min) * Gamma_b
    exp_cap = (mu_max / mu_min) * (q ** (4 * (r_b + 1)))

    # Also compute maximum delocalized bulk mode boundary weight max_{k>=1} |<N|psi_{k+1}>|^2
    bulk_rate = []
    for N in N_b:
        H = np.zeros((N, N))
        for j in range(N):
            H[j, j] = q if j == 0 else (1.0 / q if j == N - 1 else q + 1.0 / q)
        for j in range(N - 1):
            H[j, j + 1] = -1.0
            H[j + 1, j] = -1.0
        evals, evecs = np.linalg.eigh(H)
        # Bulk modes are indices 1..N-1; boundary weight is |evecs[N-1, k]|^2
        s_bulk = evecs[-1, 1:] ** 2
        bulk_rate.append(2.0 * 0.5 * (np.max(s_bulk) ** 2))
    bulk_rate = np.array(bulk_rate)

    ax1.fill_between(r_b, gen_lo, gen_hi, color="#1E7A44", alpha=0.16, label=r"General-$D$ Thm 4.3 sandwich $[\frac{2\mu_{\min}}{\mu_{\max}}, \frac{2\mu_{\max}}{\mu_{\min}}]\Gamma_{01}^{(0)}$")
    ax1.semilogy(r_b, exp_cap, color="#555555", ls=":", lw=1.4, label=r"Exponential cap $(\mu_{\max}/\mu_{\min}) q^{4(r+1)}$")
    ax1.semilogy(r_b, qubit_hi, color="#1F5A99", ls="--", lw=1.3, label=r"Qubit upper $2\frac{\mathrm{artanh}(R)}{R}\Gamma_{01}^{(0)}$")
    ax1.semilogy(r_b, exact_swap, color="#1E7A44", marker="o", ms=4.5, lw=2.0, label=r"Exact SWAP $P_{\mathrm{extra}}^\star / (k_B T \gamma(0) C_\Delta)$")
    ax1.semilogy(r_b, qubit_lo, color="#1F5A99", ls="-.", lw=1.3, label=r"Qubit MLSI lower $2\Gamma_{01}^{(0)}$")
    ax1.semilogy(r_b, bulk_rate, color="#C62828", marker="^", ms=4.8, lw=1.6, ls="-", label=r"Delocalized bulk mode ($\Theta(1/N^2)$, no exp. decay)")

    ax1.set_xlabel(r"Collar width $r = N - 2$")
    ax1.set_ylabel(r"Normalized maintenance power $P_{\mathrm{extra}}^\star / (k_B T \gamma(0) C_\Delta)$")
    ax1.set_title(r"(b) Two-Sided Power Envelope ($q=\frac{1}{2}$, $R=\frac{1}{2}$)", fontweight="bold", pad=8)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="lower left", fontsize=7.0, frameon=True, framealpha=0.93)
    ax1.set_ylim(1e-12, 2.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_collar_power_suppression.pdf")
    plt.close(fig)


def _apply_pauli_to_cols(N: int, site_ops: dict[int, str], V: np.ndarray) -> np.ndarray:
    """Apply a Pauli string (X, iY, Z) directly to column matrix V (dim x dim) in O(dim^2)."""
    dim = 1 << N
    idx = np.arange(dim, dtype=np.int64)
    phase = np.ones(dim, dtype=np.float64)
    perm = idx.copy()
    for site, op in site_ops.items():
        bit = 1 << (N - 1 - site)
        is_one = (perm & bit) != 0
        if op == "Z":
            phase *= np.where(is_one, -1.0, 1.0)
        elif op == "X":
            perm ^= bit
        elif op == "iY":
            # iY = [[0, 1], [-1, 0]]: |0> -> -|1>, |1> -> |0>
            # (iY @ V)[k] = V[k ^ bit] * (+1 if bit(k)==0 else -1)
            phase *= np.where(is_one, -1.0, 1.0)
            perm ^= bit
    return V[perm, :] * phase[:, None]


def compute_tfim_diagnostics() -> dict:
    """Exact diagonalization diagnostic for open-boundary TFIM:
      H_TFIM = -J sum_{j=1}^{N-1} X_j X_{j+1} - h sum_{j=1}^N Z_j
    with J = 1, h = 1.5, beta = 1, bath coupling S = Z_1 (site 0 in 0-indexed),
    distance convention eps = j - 1 (0-indexed site j = eps), testing both
    GNS (s=0) and KMS (s=1/2) inner products, plus Z2-odd null case S = X_1.
    """
    J, h, beta = 1.0, 1.5, 1.0
    out = {"params": {"J": J, "h": h, "beta": beta, "bc": "open", "S": "Z_1"}, "by_N": {}}

    for N in (4, 6, 8, 10):
        dim = 1 << N
        idx = np.arange(dim, dtype=np.int64)
        H = np.zeros((dim, dim), dtype=np.float64)
        # Diagonal -h sum Z_j
        diag = np.zeros(dim, dtype=np.float64)
        for j in range(N):
            bit = 1 << (N - 1 - j)
            diag -= h * np.where((idx & bit) != 0, -1.0, 1.0)
        H[idx, idx] = diag
        # Off-diagonal -J sum X_j X_{j+1}
        for j in range(N - 1):
            mask = (1 << (N - 1 - j)) | (1 << (N - 2 - j))
            H[idx, idx ^ mask] -= J

        evals, evecs = np.linalg.eigh(H)
        e_shift = evals - evals[0]
        w = np.exp(-beta * e_shift)
        w = w / np.sum(w)
        w_sqrt = np.sqrt(w)

        # Coupling S = Z_1 (site 0): diagonal entries in eigenbasis <n|Z_1|n>
        z0_sign = np.where((idx & (1 << (N - 1))) != 0, -1.0, 1.0)
        s_diag = np.sum((evecs ** 2) * z0_sign[:, None], axis=0)

        # Verify Z2-odd null coupling S = X_1: <n|X_1|n> = 0 identically
        x0_perm = idx ^ (1 << (N - 1))
        s_x1_diag = np.sum(evecs * evecs[x0_perm, :], axis=0)
        s_x1_max_diag = float(np.max(np.abs(s_x1_diag)))

        min_gap = float(np.min(np.diff(evals)))
        ds_sq = (s_diag[:, None] - s_diag[None, :]) ** 2
        W_gns = w[:, None]
        W_kms = np.outer(w_sqrt, w_sqrt)
        # Note: ||O||_{2,sigma,GNS}^2 = Tr(O^dag sigma O) = 1 identically for any unitary Pauli string!
        # We compute denominators explicitly to verify.

        entry = {"N": N, "dim": dim, "min_gap": min_gap, "z2_odd_X1_max_diag": s_x1_max_diag, "eps": {}}
        ops_list = ("X", "iY", "Z")
        for eps in (1, 2):
            if eps >= N:
                continue
            r1_gns, r1_kms = 0.0, 0.0
            for op in ops_list:
                O_eig = evecs.T @ _apply_pauli_to_cols(N, {eps: op}, evecs)
                abs2 = O_eig ** 2
                num_g = float(np.sum(W_gns * ds_sq * abs2))
                den_g = float(np.sum(W_gns * abs2))
                num_k = float(np.sum(W_kms * ds_sq * abs2))
                den_k = float(np.sum(W_kms * abs2))
                r1_gns = max(r1_gns, num_g / den_g)
                r1_kms = max(r1_kms, num_k / den_k)

            r2_gns, r2_kms = 0.0, 0.0
            if eps + 1 < N:
                for op1 in ops_list:
                    for op2 in ops_list:
                        O_eig = evecs.T @ _apply_pauli_to_cols(N, {eps: op1, eps + 1: op2}, evecs)
                        abs2 = O_eig ** 2
                        num_g = float(np.sum(W_gns * ds_sq * abs2))
                        den_g = float(np.sum(W_gns * abs2))
                        num_k = float(np.sum(W_kms * ds_sq * abs2))
                        den_k = float(np.sum(W_kms * abs2))
                        r2_gns = max(r2_gns, num_g / den_g)
                        r2_kms = max(r2_kms, num_k / den_k)

            entry["eps"][str(eps)] = {
                "R1_GNS": r1_gns,
                "R1_KMS": r1_kms,
                "R1_ratio_GNS_over_KMS": r1_gns / r1_kms if r1_kms > 0 else 0.0,
                "R2_GNS": r2_gns,
                "R2_KMS": r2_kms,
                "R2_ratio_GNS_over_KMS": r2_gns / r2_kms if r2_kms > 0 else 0.0,
            }
        out["by_N"][str(N)] = entry

    (DATA_DIR / "tfim_witness_diagnostics.json").write_text(json.dumps(out, indent=2) + chr(10), encoding="utf-8")
    return out


def make_fig3_tfim_witnesses(tfim: dict) -> None:
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(11.2, 4.0))
    Ns = [4, 6, 8, 10]

    for eps, col, mk in ((1, "#1F5A99", "o"), (2, "#B85D19", "s")):
        r1_g = [tfim["by_N"][str(N)]["eps"][str(eps)]["R1_GNS"] for N in Ns]
        r2_g = [tfim["by_N"][str(N)]["eps"][str(eps)]["R2_GNS"] for N in Ns]
        r1_k = [tfim["by_N"][str(N)]["eps"][str(eps)]["R1_KMS"] for N in Ns]
        ax0.plot(Ns, r1_g, color=col, marker=mk, lw=1.9, ls="-", label=rf"1-site GNS, $\epsilon={eps}$")
        ax0.plot(Ns, r2_g, color=col, marker=mk, lw=1.5, ls="--", mfc="white", label=rf"2-site GNS, $\epsilon={eps}$")
        ax0.plot(Ns, r1_k, color=col, marker="^", ms=4.0, lw=1.2, ls=":", label=rf"1-site KMS, $\epsilon={eps}$")

    ax0.set_xticks(Ns)
    ax0.set_xlabel(r"Chain length $N$ (open boundary TFIM, $J=1, h=1.5, \beta=1, S=Z_1$)")
    ax0.set_ylabel(r"Optimized $\omega=0$ commutator witness $R_{\mathrm{opt}}^{(k)}(\epsilon; N)$")
    ax0.set_title(r"(a) Decreasing-with-$N$ Witness Trend (GNS vs. KMS)", fontweight="bold", pad=8)
    ax0.grid(True, alpha=0.25)
    ax0.legend(loc="upper right", fontsize=7.5, ncol=2, frameon=True, framealpha=0.92)

    # Panel (b): Exact GNS / KMS ratio across N and eps, confirming convention sensitivity
    for eps, col, mk in ((1, "#1F5A99", "o"), (2, "#B85D19", "s")):
        rat1 = [tfim["by_N"][str(N)]["eps"][str(eps)]["R1_ratio_GNS_over_KMS"] for N in Ns]
        rat2 = [tfim["by_N"][str(N)]["eps"][str(eps)]["R2_ratio_GNS_over_KMS"] for N in Ns]
        ax1.plot(Ns, rat1, color=col, marker=mk, lw=1.9, ls="-", label=rf"1-site $R_{{\mathrm{{GNS}}}}/R_{{\mathrm{{KMS}}}}$, $\epsilon={eps}$")
        ax1.plot(Ns, rat2, color=col, marker=mk, lw=1.5, ls="--", mfc="white", label=rf"2-site $R_{{\mathrm{{GNS}}}}/R_{{\mathrm{{KMS}}}}$, $\epsilon={eps}$")

    ax1.axhline(1.0, color="#666666", ls=":", lw=1.1, label="Convention equality (ratio = 1)")
    ax1.set_xticks(Ns)
    ax1.set_xlabel(r"Chain length $N$")
    ax1.set_ylabel(r"Convention ratio $R_{\mathrm{opt}}^{\mathrm{GNS}} / R_{\mathrm{opt}}^{\mathrm{KMS}}$")
    ax1.set_title(r"(b) GNS vs. KMS Inner-Product Ratio ($\mathbb{Z}_2$-odd $S=X_1$: exact $0$)", fontweight="bold", pad=8)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", fontsize=7.8, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_tfim_omega0_witnesses.pdf")
    plt.close(fig)


def main() -> None:
    make_fig1_pipeline_and_counterexample()
    make_fig2_collar_power_suppression()
    tfim = compute_tfim_diagnostics()
    make_fig3_tfim_witnesses(tfim)
    print("Generated 3 vector PDF figures in figures/ and data/tfim_witness_diagnostics.json")
    print(json.dumps(tfim, indent=2))


if __name__ == "__main__":
    main()
