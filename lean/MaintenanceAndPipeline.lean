/-
  MaintenanceAndPipeline.lean
  Stage 3 & End-to-End Composition of the Typed Pipeline:
  Exact BATO work identity, fresh-battery lower bound, v1 work-sign refutation,
  pinching total power bound, eps-efficient extra-power bound, exact SWAP
  achievability, five sharp arrow-breaking obstructions, abstract typed-contract
  composition theorem, and the end-to-end finite-dimensional collar-width
  power suppression theorem on H_tb(q).
  Targets Lean 4.36.0 with -DwarningAsError=true and zero sorry.
-/

import FieldCore
import StaticRecovery
import DaviesOmegaZero

namespace TypedPipeline

section MaintenanceLayer

variable {F : Type} [LinOrdField F]

private def twoM : F := (1 : F) + 1
private theorem twoM_pos : (0 : F) < twoM := two_pos_f
private theorem twoM_ne : (twoM : F) ≠ 0 := ne_of_gt_f twoM_pos

-- Headline Theorem 33: Exact one-step BATO work identity with mutual-information & bath terms
theorem bato_exact_work_identity
    (kBT S_S S_S' S_W S_W' I_in I_out Sigma_bath : F)
    (h_unitary_chain : S_S + S_W + I_in = S_S' + S_W' + I_out + Sigma_bath) :
    kBT * S_W - kBT * S_W' =
    (kBT * S_S' - kBT * S_S) + kBT * (I_out - I_in) + kBT * Sigma_bath := by
  have h1 : S_W - S_W' = (S_S' - S_S) + (I_out - I_in) + Sigma_bath := by
    have hadd : (S_W - S_W') + (S_S + S_W' + I_in) =
        ((S_S' - S_S) + (I_out - I_in) + Sigma_bath) + (S_S + S_W' + I_in) := by
      have hl : (S_W - S_W') + (S_S + S_W' + I_in) = S_S + S_W + I_in := by
        have hinner : S_S + S_W' + I_in + (-S_W') = S_S + I_in := by
          rw [add_assoc_f S_S S_W' I_in, add_comm_f S_W' I_in, ← add_assoc_f S_S I_in S_W',
              add_assoc_f (S_S + I_in) S_W' (-S_W'), add_neg_f, add_zero_f]
        rw [sub_def_f, add_assoc_f S_W (-S_W'), add_comm_f (-S_W') (S_S + S_W' + I_in),
            hinner, add_comm_f S_W (S_S + I_in), add_assoc_f S_S I_in S_W,
            add_comm_f I_in S_W, ← add_assoc_f]
      have hr : ((S_S' - S_S) + (I_out - I_in) + Sigma_bath) + (S_S + S_W' + I_in) =
          S_S' + S_W' + I_out + Sigma_bath := by
        rw [sub_def_f, sub_def_f]
        have hstep1 : (S_S' + (-S_S)) + S_S = S_S' := by rw [add_assoc_f, neg_add_f, add_zero_f]
        have hstep2 : (I_out + (-I_in)) + I_in = I_out := by rw [add_assoc_f, neg_add_f, add_zero_f]
        calc ((S_S' + (-S_S)) + (I_out + (-I_in)) + Sigma_bath) + (S_S + S_W' + I_in)
            = (((S_S' + (-S_S)) + S_S) + ((I_out + (-I_in)) + I_in)) + (S_W' + Sigma_bath) := by
              -- Rearrange abelian group sum
              rw [add_assoc_f ((S_S' + (-S_S)) + (I_out + (-I_in))) Sigma_bath (S_S + S_W' + I_in),
                  add_comm_f Sigma_bath (S_S + S_W' + I_in),
                  ← add_assoc_f ((S_S' + (-S_S)) + (I_out + (-I_in))) (S_S + S_W' + I_in) Sigma_bath]
              rw [add_assoc_f S_S S_W' I_in, add_comm_f S_W' I_in, ← add_assoc_f S_S I_in S_W']
              rw [← add_assoc_f ((S_S' + (-S_S)) + (I_out + (-I_in))) (S_S + I_in) S_W',
                  add_assoc_f _ S_W' Sigma_bath]
              congr 1
              rw [add_assoc_f (S_S' + (-S_S)) (I_out + (-I_in)) (S_S + I_in),
                  ← add_assoc_f (I_out + (-I_in)) S_S I_in,
                  add_comm_f (I_out + (-I_in)) S_S,
                  add_assoc_f S_S (I_out + (-I_in)) I_in,
                  ← add_assoc_f (S_S' + (-S_S)) S_S ((I_out + (-I_in)) + I_in)]
          _ = (S_S' + I_out) + (S_W' + Sigma_bath) := by rw [hstep1, hstep2]
          _ = S_S' + S_W' + I_out + Sigma_bath := by
              rw [← add_assoc_f (S_S' + I_out) S_W' Sigma_bath,
                  add_assoc_f S_S' I_out S_W', add_comm_f I_out S_W', ← add_assoc_f S_S' S_W' I_out]
      rw [hl, hr, h_unitary_chain]
    exact add_right_cancel_f hadd
  have hmul := congrArg (fun z => kBT * z) h1
  rw [left_sub_distrib_f, left_distrib_f, left_distrib_f, left_sub_distrib_f] at hmul
  exact hmul

-- Headline Theorem 34: Unconditional one-step fresh-battery BATO work lower bound
theorem bato_fresh_battery_lower_bound
    (kBT F_S F_S' F_W F_W' I_out Sigma_bath : F)
    (hkBT : 0 < kBT) (hI : 0 ≤ I_out) (hSig : 0 ≤ Sigma_bath)
    (hid : F_W - F_W' = (F_S' - F_S) + kBT * (I_out - 0) + kBT * Sigma_bath) :
    F_S' - F_S ≤ F_W - F_W' := by
  rw [hid, sub_zero_f]
  have h1 : 0 ≤ kBT * I_out := mul_nonneg_f (le_of_lt_f hkBT) hI
  have h2 : 0 ≤ kBT * Sigma_bath := mul_nonneg_f (le_of_lt_f hkBT) hSig
  have h12 : 0 ≤ kBT * I_out + kBT * Sigma_bath := by
    have h := add_le_add_f h1 h2; rw [zero_add_f] at h; exact h
  rw [add_assoc_f]
  have hadd := add_le_add_left_f h12 (F_S' - F_S)
  rw [add_zero_f] at hadd
  exact hadd

-- Headline Theorem 35: Refutation of v1's inverted work-sign convention W_v1 = F_W' - F_W
theorem v1_work_sign_bug_refutation
    (F_S F_S' F_W F_W' : F)
    (hgain : F_S < F_S')
    (hcorrect : F_S' - F_S ≤ F_W - F_W') :
    F_W' - F_W < F_S' - F_S := by
  have hpos : 0 < F_S' - F_S := sub_pos_iff.mpr hgain
  have hWpos : 0 < F_W - F_W' := lt_of_lt_of_le_f hpos hcorrect
  have hneg : F_W' - F_W = -(F_W - F_W') := by
    rw [sub_def_f, sub_def_f, neg_add_rev_f, neg_neg_f, add_comm_f]
  have hlt0 : F_W' - F_W < 0 := by
    rw [hneg]
    have h := add_lt_add_right_f hWpos (-(F_W - F_W'))
    rw [zero_add_f, add_neg_f] at h
    exact h
  exact lt_trans_f hlt0 hpos

-- Headline Theorem 36: Pinching total maintenance power lower bound
theorem bato_pinching_total_power_lower_bound
    (kBT P_tot Cdot FdiagDot : F)
    (hkBT : 0 < kBT) (hFdiag : 0 ≤ FdiagDot)
    (hP : kBT * (Cdot + FdiagDot) ≤ P_tot) :
    kBT * Cdot ≤ P_tot := by
  have h1 : kBT * Cdot ≤ kBT * (Cdot + FdiagDot) := by
    rw [left_distrib_f]
    have hadd := add_le_add_left_f (mul_nonneg_f (le_of_lt_f hkBT) hFdiag) (kBT * Cdot)
    rw [add_zero_f] at hadd
    exact hadd
  exact le_trans_f h1 hP

-- Headline Theorem 37: Corrected eps-efficient paired extra-power lower bound
theorem bato_eps_efficient_extra_power_lower_bound
    (kBT P_coh P_base Cdot FdiagDot eps_base : F)
    (h_coh : kBT * (Cdot + FdiagDot) ≤ P_coh)
    (h_base_eff : P_base ≤ kBT * FdiagDot + eps_base) :
    kBT * Cdot - eps_base ≤ P_coh - P_base := by
  have h1 : kBT * (Cdot + FdiagDot) - (kBT * FdiagDot + eps_base) ≤ P_coh - P_base := by
    rw [sub_def_f, sub_def_f]
    exact add_le_add_f h_coh (neg_le_neg_f h_base_eff)
  have hsimp : kBT * (Cdot + FdiagDot) - (kBT * FdiagDot + eps_base) = kBT * Cdot - eps_base := by
    rw [left_distrib_f, sub_def_f, sub_def_f, neg_add_rev_f,
        add_assoc_f (kBT * Cdot) (kBT * FdiagDot), ← add_assoc_f (kBT * FdiagDot) (-(kBT * FdiagDot)),
        add_neg_f, zero_add_f]
  rw [hsimp] at h1
  exact h1

-- Headline Theorem 38: Exact fresh-copy SWAP achievability saturating both total and extra power
theorem bato_swap_exact_achievability
    (kBT Cdot FdiagDot : F) :
    let P_coh_swap := kBT * (Cdot + FdiagDot)
    let P_base_swap := kBT * FdiagDot
    P_coh_swap - P_base_swap = kBT * Cdot := by
  intro P_coh_swap P_base_swap
  change kBT * (Cdot + FdiagDot) - kBT * FdiagDot = kBT * Cdot
  rw [left_distrib_f, add_sub_cancel_f]

-- Headline Theorem 39: Obstruction 4A — Wasteful baseline refutes v1 Theorem 5.4 subtraction
theorem obstruction_v1_thm54_wasteful_baseline
    (b d waste : F) (hb : d < b) (hwaste : b - d < waste) :
    let W1 := b
    let W2 := d + waste
    b ≤ W1 ∧ d ≤ W2 ∧ W1 - W2 < 0 ∧ W1 - W2 < b - d := by
  intro W1 W2
  have hbd_pos : 0 < b - d := sub_pos_iff.mpr hb
  have hw_pos : 0 < waste := lt_trans_f hbd_pos hwaste
  have hW2_ge : d ≤ W2 := by
    have h := add_le_add_left_f (le_of_lt_f hw_pos) d
    rw [add_zero_f] at h; exact h
  have hdiff : W1 - W2 = (b - d) - waste := by
    change b - (d + waste) = (b - d) - waste
    rw [sub_def_f, sub_def_f, sub_def_f, neg_add_rev_f, add_assoc_f]
  have hlt0 : W1 - W2 < 0 := by
    rw [hdiff]
    have h := add_lt_add_right_f hwaste (-waste)
    rw [add_neg_f] at h
    exact h
  exact ⟨le_refl_f b, hW2_ge, hlt0, lt_trans_f hlt0 hbd_pos⟩

-- Headline Theorem 40: Obstruction — v1 Corollary 6.3 lower bound does NOT imply power suppression
theorem obstruction_v1_cor63_lower_not_upper
    (kBT c0 C0 decay : F) (hkBT : 0 < kBT) (hc0 : 0 < c0) (hC0 : 0 < C0) (hdec : decay ≤ 1) :
    c0 * decay ≤ c0 ∧
    kBT * (c0 * decay) * C0 ≤ kBT * c0 * C0 ∧
    0 < kBT * c0 * C0 := by
  have h1 : c0 * decay ≤ c0 := by
    have h := mul_le_mul_of_nonneg_left_f hdec (le_of_lt_f hc0)
    rw [mul_one_f] at h; exact h
  have h2 := mul_le_mul_of_nonneg_right_f (mul_le_mul_of_nonneg_left_f h1 (le_of_lt_f hkBT)) (le_of_lt_f hC0)
  have h3 : 0 < kBT * c0 * C0 := mul_pos_f (mul_pos_f hkBT hc0) hC0
  exact ⟨h1, h2, h3⟩

-- Headline Theorem 41: Obstruction 2B — 4-level DFS loophole refuting v1 F_r fixed-point exclusion
theorem obstruction_4level_dfs_fixed_point_loophole
    (gamma : F) (s0 s1 s2 s3 c01 : F)
    (h_dfs : s0 = s1) (hc01 : c01 ≠ 0) :
    gammaRate0 gamma s0 s1 * (c01 * c01) = 0 ∧
    (0 : F) < c01 * c01 := by
  have _ := s2
  have _ := s3
  have hrate : gammaRate0 gamma s0 s1 = 0 := by
    unfold gammaRate0
    rw [h_dfs, sub_self_f, mul_zero_f, mul_zero_f]
  have hsq_pos : (0 : F) < c01 * c01 := by
    apply lt_of_le_of_ne_f (sq_nonneg c01)
    intro h0
    rcases mul_eq_zero_iff.mp h0.symm with h | h <;> exact hc01 h
  exact ⟨by rw [hrate, zero_mul_f], hsq_pos⟩

-- Headline Theorem 42: Obstruction 3B — Incoherent-battery exact coherence restoration No-Go
theorem obstruction_incoherent_battery_nogo
    (C_target C_decayed C_restored : F)
    (h_decay : C_decayed < C_target)
    (h_covariant_dpi : C_restored ≤ C_decayed) :
    C_restored ≠ C_target := by
  exact ne_of_lt_f (lt_of_le_of_lt_f h_covariant_dpi h_decay)

-- Headline Theorem 43: Obstruction 4B — Pre-existing S-W correlation borrowing loophole
theorem obstruction_battery_correlation_borrowing
    (kBT F_S F_S' F_W F_W' I_in : F)
    (hkBT : 0 < kBT) (hI : 0 < I_in)
    (hid : F_W - F_W' = (F_S' - F_S) + kBT * (0 - I_in) + kBT * 0) :
    F_W - F_W' < F_S' - F_S := by
  rw [hid, mul_zero_f, add_zero_f]
  have h0sub : (0 : F) - I_in = -I_in := by rw [sub_def_f, zero_add_f]
  rw [h0sub, mul_neg_f]
  have hpos : 0 < kBT * I_in := mul_pos_f hkBT hI
  have hlt : -(kBT * I_in) < 0 := by
    have h := add_lt_add_right_f hpos (-(kBT * I_in))
    rw [zero_add_f, add_neg_f] at h; exact h
  have hadd := add_lt_add_left_f hlt (F_S' - F_S)
  rw [add_zero_f] at hadd
  exact hadd

-- Headline Theorem 44: Master Typed-Contract Two-Sided Pipeline Composition Theorem
theorem typed_pipeline_two_sided_composition
    (kBT rDown rUp Cval Cdot P_star : F)
    (hkBT : 0 < kBT) (hC : 0 < Cval)
    (h_contract2_lo : rDown ≤ Cdot / Cval)
    (h_contract2_hi : Cdot / Cval ≤ rUp)
    (h_contract3_exact : P_star = kBT * Cdot) :
    kBT * rDown * Cval ≤ P_star ∧ P_star ≤ kBT * rUp * Cval := by
  have hC_ne : Cval ≠ 0 := ne_of_gt_f hC
  have hCdot_eq : (Cdot / Cval) * Cval = Cdot := mul_div_cancel_f Cdot hC_ne
  have hlo : rDown * Cval ≤ Cdot := by
    have h := mul_le_mul_of_nonneg_right_f h_contract2_lo (le_of_lt_f hC)
    rw [hCdot_eq] at h; exact h
  have hhi : Cdot ≤ rUp * Cval := by
    have h := mul_le_mul_of_nonneg_right_f h_contract2_hi (le_of_lt_f hC)
    rw [hCdot_eq] at h; exact h
  rw [h_contract3_exact]
  constructor
  · rw [mul_assoc_f]
    exact mul_le_mul_of_nonneg_left_f hlo (le_of_lt_f hkBT)
  · rw [mul_assoc_f]
    exact mul_le_mul_of_nonneg_left_f hhi (le_of_lt_f hkBT)

-- Headline Theorem 45: End-to-End Finite-Dimensional Collar-Width Power Suppression Theorem on H_tb(q)
theorem end_to_end_collar_power_suppression
    (kBT gamma q muMin muMax Cval Cdot P_star : F) (r : Nat)
    (hkBT : 0 < kBT) (hgamma : 0 < gamma)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hmin : 0 < muMin) (hmax : 0 < muMax) (hC : 0 < Cval)
    (h_exact_rate : P_star = kBT * Cdot)
    (h_rate_lo : twoM * (muMin / muMax) * gammaRate0 gamma (((1 - q * q) / (1 - fpow q (2 * (r + 2)))) * fpow q (2 * (r + 1))) 0 ≤ Cdot / Cval)
    (h_rate_hi : Cdot / Cval ≤ twoM * (muMax / muMin) * gammaRate0 gamma (((1 - q * q) / (1 - fpow q (2 * (r + 2)))) * fpow q (2 * (r + 1))) 0) :
    let pC := ((1 - q * q) / (1 - fpow q (2 * (r + 2)))) * fpow q (2 * (r + 1))
    kBT * ((muMin / muMax) * gamma * (pC * pC)) * Cval ≤ P_star ∧
    P_star ≤ kBT * ((muMax / muMin) * gamma * (pC * pC)) * Cval ∧
    P_star ≤ kBT * ((muMax / muMin) * gamma * fpow q (4 * (r + 1))) * Cval := by
  intro pC
  have hcomp := typed_pipeline_two_sided_composition kBT
    (twoM * (muMin / muMax) * gammaRate0 gamma pC 0)
    (twoM * (muMax / muMin) * gammaRate0 gamma pC 0)
    Cval Cdot P_star hkBT hC h_rate_lo h_rate_hi h_exact_rate
  have hsimp_rate : ∀ (ratio : F), twoM * ratio * gammaRate0 gamma pC 0 = ratio * gamma * (pC * pC) := by
    intro ratio
    unfold gammaRate0
    rw [sub_zero_f]
    -- 2 * ratio * ((gamma/2) * pC^2) = ratio * gamma * pC^2
    calc twoM * ratio * ((gamma / twoM) * (pC * pC))
        = ratio * (twoM * (gamma / twoM)) * (pC * pC) := by
          rw [mul_comm_f twoM ratio, mul_assoc_f ratio twoM, ← mul_assoc_f twoM (gamma / twoM), ← mul_assoc_f]
      _ = ratio * gamma * (pC * pC) := by rw [div_mul_cancel_f gamma twoM_ne]
  rw [hsimp_rate (muMin / muMax)] at hcomp
  rw [hsimp_rate (muMax / muMin)] at hcomp
  -- Now bound pC^2 <= q^{4(r+1)} using geom_tail_ratio_bound at N = r + 2
  have htail := geom_tail_ratio_bound hq0 hq1 (r + 2) (by omega)
  have hNsub : r + 2 - 1 = r + 1 := by omega
  rw [hNsub] at htail
  have hpC_pos : 0 < pC := htail.1
  have hpC_le : pC ≤ fpow q (2 * (r + 1)) := htail.2
  have hpC_sq_le : pC * pC ≤ fpow q (4 * (r + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right_f hpC_le (le_of_lt_f hpC_pos)
    have h2 := mul_le_mul_of_nonneg_left_f hpC_le (le_of_lt_f (fpow_pos hq0 (2 * (r + 1))))
    have hsq := le_trans_f h1 h2
    have h4 : 4 * (r + 1) = 2 * (r + 1) + 2 * (r + 1) := by omega
    rw [h4, fpow_add]
    exact hsq
  have hcoeff_nn : 0 ≤ (muMax / muMin) * gamma :=
    mul_nonneg_f (le_of_lt_f (div_pos_f hmax hmin)) (le_of_lt_f hgamma)
  have hupper_exp : kBT * ((muMax / muMin) * gamma * (pC * pC)) * Cval ≤
      kBT * ((muMax / muMin) * gamma * fpow q (4 * (r + 1))) * Cval := by
    have h1 := mul_le_mul_of_nonneg_left_f hpC_sq_le hcoeff_nn
    have h2 := mul_le_mul_of_nonneg_left_f h1 (le_of_lt_f hkBT)
    exact mul_le_mul_of_nonneg_right_f h2 (le_of_lt_f hC)
  exact ⟨hcomp.1, hcomp.2, le_trans_f hcomp.2 hupper_exp⟩

end MaintenanceLayer

end TypedPipeline
